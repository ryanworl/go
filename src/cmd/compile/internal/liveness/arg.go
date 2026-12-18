// Copyright 2021 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package liveness

import (
	"internal/abi"
	"cmd/compile/internal/base"
	"cmd/compile/internal/bitvec"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/objw"
	"cmd/compile/internal/ssa"
	"cmd/compile/internal/ssa/ssaop"
	"cmd/internal/obj"
	"fmt"
)

// This file computes the liveness information of register argument spill slots.
//
// In the register ABI, arguments are passed in registers. For debugging and
// traceback printing, the callee may spill register arguments to the stack
// slots reserved for them. For traceback printing, we need to know which
// register argument spill slots are live (have been spilled) at each PC.
//
// Because there are at most 10 tracked argument slots, each liveness vector fits
// in a uint16 bitmask.

const allLiveIdx = -1 // special index for all args live

type nameOff struct {
	n   *ir.Name
	off int64
}

func (a nameOff) FrameOffset() int64 { return a.n.FrameOffset() + a.off }
func (a nameOff) String() string     { return fmt.Sprintf("%v+%d", a.n, a.off) }

type argLiveness struct {
	fn *ir.Func
	f  *ssa.Func

	args []nameOff // register arg spill slots (len <= 10)

	// Packed per-block liveness bitmasks indexed by Block.ID:
	// low 16 bits = livein, high 16 bits = liveout.
	be []int32

	// Unique non-all-live masks in insertion order.
	uniq []uint16

	// Liveness map indices at each Block entry (indexed by Block.ID)
	// and at each Value where it changes.
	blockIdx []int
	valueIdx map[ssa.ID]int
}

// ArgLiveness computes the liveness information of register argument spill slots.
// An argument's spill slot is "live" if we know it contains a meaningful value,
// that is, we have stored the register value to it.
// Returns the liveness map indices at each Block entry (indexed by Block.ID) and
// at each Value (where it changes).
func ArgLiveness(fn *ir.Func, f *ssa.Func, pp *objw.Progs) (blockIdx []int, valueIdx map[ssa.ID]int) {
	if f.OwnAux.ABIInfo().InRegistersUsed() == 0 || base.Flag.N != 0 {
		// No register args. Nothing to emit.
		// Or if -N is used we spill everything upfront so it is always live.
		return nil, nil
	}

	// Gather all register arg spill slots onto the stack before allocating anything.
	var argsBuf [10]nameOff
	args := argsBuf[:0]
	for _, a := range f.OwnAux.ABIInfo().InParams() {
		n := a.Name
		if n == nil || len(a.Registers) == 0 {
			continue
		}
		_, offs := a.RegisterTypesAndOffsets()
		for _, off := range offs {
			if n.FrameOffset()+off > 0xff {
				// We only print a limited number of args, with stack
				// offsets no larger than 255.
				continue
			}
			args = append(args, nameOff{n, off})
			if len(args) == 10 {
				break // We print no more than 10 args.
			}
		}
		if len(args) == 10 {
			break
		}
	}

	// We spill address-taken or non-SSA-able value upfront, so they are always live.
	alwaysLive := func(n *ir.Name) bool { return n.Addrtaken() || !ssa.CanSSA(n.Type()) }

	// We'll emit the smallest offset for the slots that need liveness info.
	// No need to include a slot with a lower offset if it is always live.
	for len(args) > 0 && alwaysLive(args[0].n) {
		args = args[1:]
	}
	if len(args) == 0 {
		return nil, nil // everything is always live
	}

	nargs := uint(len(args))
	allMask := uint16((uint32(1) << nargs) - 1)
	nb := f.NumBlocks()

	beSlice := f.Cache.AllocInt32Slice(nb)
	defer f.Cache.FreeInt32Slice(beSlice)

	var uniqBuf [16]uint16
	lv := argLiveness{
		fn:       fn,
		f:        f,
		args:     args,
		be:       beSlice,
		uniq:     uniqBuf[:0],
		blockIdx: make([]int, nb),
	}

	// Initialize all blocks to all 1s so we can AND them.
	allPacked := int32(uint32(allMask) | (uint32(allMask) << 16))
	for _, b := range f.Blocks {
		lv.be[b.ID] = allPacked
	}

	var entryIn uint16
	for i, a := range lv.args {
		if alwaysLive(a.n) {
			entryIn |= uint16(1) << uint(i)
		}
	}
	lv.be[f.Entry.ID] = int32(uint32(entryIn) | (uint32(allMask) << 16))

	// Visit blocks in reverse-postorder, compute block effects.
	po := f.Postorder()
	for i := len(po) - 1; i >= 0; i-- {
		b := po[i]
		livein := uint16(uint32(lv.be[b.ID]) & 0xffff)

		// A slot is live at block entry if it is live in all predecessors.
		for _, pred := range b.Preds {
			pb := pred.Block()
			livein &= uint16(uint32(lv.be[pb.ID]) >> 16)
		}

		liveout := livein
		for _, v := range b.Values {
			liveout, _ = lv.valueEffect(v, liveout)
		}
		lv.be[b.ID] = int32(uint32(livein) | (uint32(liveout) << 16))
	}

	// Coalesce identical live vectors. Compute liveness indices at each PC
	// where it changes.
	addToSet := func(mask uint16) int {
		if mask == allMask { // special case for all live
			return allLiveIdx
		}
		for idx, u := range lv.uniq {
			if u == mask {
				return idx
			}
		}
		idx := len(lv.uniq)
		lv.uniq = append(lv.uniq, mask)
		return idx
	}

	for _, b := range lv.f.Blocks {
		packed := uint32(lv.be[b.ID])
		livein := uint16(packed & 0xffff)
		liveout := uint16(packed >> 16)
		lv.blockIdx[b.ID] = addToSet(livein)

		live := livein
		var lastv *ssa.Value
		for i, v := range b.Values {
			var changed bool
			live, changed = lv.valueEffect(v, live)
			if changed {
				// Record that liveness changes but not emit a map now.
				// For a sequence of StoreRegs we only need to emit one
				// at last.
				lastv = v
			}
			if lastv != nil && (mayFault(v) || i == len(b.Values)-1) {
				// Emit the liveness map if it may fault or at the end of
				// the block. We may need a traceback if the instruction
				// may cause a panic.
				if lv.valueIdx == nil {
					lv.valueIdx = make(map[ssa.ID]int)
				}
				lv.valueIdx[lastv.ID] = addToSet(live)
				lastv = nil
			}
		}

		// Sanity check.
		if live != liveout {
			panic("wrong arg liveness map at block end")
		}
	}

	// Emit funcdata symbol, update indices to offsets in the symbol data.
	lsym := lv.emit()
	fn.LSym.Func().ArgLiveInfo = lsym

	p := pp.Prog(obj.AFUNCDATA)
	p.From.SetConst(abi.FUNCDATA_ArgLiveInfo)
	p.To.Type = obj.TYPE_MEM
	p.To.Name = obj.NAME_EXTERN
	p.To.Sym = lsym

	return lv.blockIdx, lv.valueIdx
}

// valueEffect applies the effect of v to live, returning the new mask and whether it changed.
func (lv *argLiveness) valueEffect(v *ssa.Value, live uint16) (uint16, bool) {
	if v.Op != ssaop.OpStoreReg { // TODO: include other store instructions?
		return live, false
	}
	n, off := ssa.AutoVar(v)
	if n.Class != ir.PPARAM {
		return live, false
	}
	for i, a := range lv.args {
		if a.n == n && a.off == off {
			bit := uint16(1) << uint(i)
			if live&bit != 0 {
				return live, false
			}
			return live | bit, true
		}
	}
	return live, false
}

func mayFault(v *ssa.Value) bool {
	switch v.Op {
	case ssaop.OpLoadReg, ssaop.OpStoreReg, ssaop.OpCopy, ssaop.OpPhi,
		ssaop.OpVarDef, ssaop.OpVarLive, ssaop.OpKeepAlive,
		ssaop.OpSelect0, ssaop.OpSelect1, ssaop.OpSelectN, ssaop.OpMakeResult,
		ssaop.OpConvert, ssaop.OpInlMark, ssaop.OpGetG:
		return false
	}
	if len(v.Args) == 0 {
		return false // assume constant op cannot fault
	}
	return true // conservatively assume all other ops could fault
}

func (lv *argLiveness) emit() *obj.LSym {
	nargs := int32(len(lv.args))

	// Smallest offset that needs liveness info.
	firstOff := lv.args[0].FrameOffset()
	if firstOff > 0xff {
		panic("offset too large")
	}

	var idx2offBuf [16]int
	var idx2off []int
	if len(lv.uniq) <= len(idx2offBuf) {
		idx2off = idx2offBuf[:len(lv.uniq)]
	} else {
		idx2off = make([]int, len(lv.uniq))
	}

	lsym := base.Ctxt.Lookup(lv.fn.LSym.Name + ".argliveinfo")
	lsym.Set(obj.AttrContentAddressable, true)
	lsym.Align = 1

	off := objw.Uint8(lsym, 0, uint8(firstOff))
	var word [1]uint32
	for idx, mask := range lv.uniq {
		idx2off[idx] = off
		word[0] = uint32(mask)
		off = objw.BitVec(lsym, off, bitvec.BitVec{N: nargs, B: word[:]})
	}

	// Update liveness indices to offsets.
	for _, b := range lv.f.Blocks {
		if x := lv.blockIdx[b.ID]; x != allLiveIdx {
			lv.blockIdx[b.ID] = idx2off[x]
		}
	}
	for i, x := range lv.valueIdx {
		if x != allLiveIdx {
			lv.valueIdx[i] = idx2off[x]
		}
	}

	return lsym
}

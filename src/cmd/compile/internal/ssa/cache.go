// Copyright 2017 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssa

import (
	"sort"

	"cmd/internal/obj"
	"cmd/internal/src"
)

// A Cache holds reusable compiler state.
// It is intended to be re-used for multiple Func compilations.
type Cache struct {
	// Storage for low-numbered values and blocks.
	values [4096]Value
	blocks [200]Block
	Locs   [4096]Location

	// Reusable stackAllocState.
	// See stackalloc.go's {new,put}StackAllocState.
	stackAllocState *StackAllocState

	scrPoset []*Poset // scratch poset to be reused

	// Reusable regalloc state.
	RegallocValues []ValState
	RegAlloc       any // *ssacompile.regAllocState
	LCA            any // *ssacompile.lcaRange
	Prove          any // *ssacompile.factsTable
	SlotCanon      any // *ssadebug.slotCanonicalizer
	SSAGen         any // *ssagen.varMapCache
	sdomStore      SparseTree
	Endlines       []src.XPos
	LineStarts     XPosMap
	postorder      []*Block
	postorderStack []blockAndIndex

	ValueToProgAfter []*obj.Prog
	DebugState       DebugState

	Liveness any // *gc.livenessFuncCache

	// Free "headers" for use by the allocators in allocators.go.
	// Used to put slices in sync.Pools without allocation.
	hdrValueSlice []*[]*Value
	hdrLimitSlice []*[]Limit
}

func (c *Cache) Reset() {
	nv := sort.Search(len(c.values), func(i int) bool { return c.values[i].ID == 0 })
	clear(c.values[:nv])
	nb := sort.Search(len(c.blocks), func(i int) bool { return c.blocks[i].ID == 0 })
	clear(c.blocks[:nb])
	nl := sort.Search(len(c.Locs), func(i int) bool { return c.Locs[i] == nil })
	clear(c.Locs[:nl])

	// regalloc sets the length of c.regallocValues to whatever it may use,
	// so clear according to length.
	clear(c.RegallocValues)
	if cap(c.Endlines) > 4096 {
		c.Endlines = nil
	}
	c.LineStarts.Clear()
	if len(c.LineStarts.large) > 0 || cap(c.LineStarts.entries) > 32 {
		c.LineStarts = XPosMap{}
	}
	if len(c.postorder) > 0 {
		if cap(c.postorder) > 4096 {
			c.postorder = nil
		} else {
			clear(c.postorder)
			c.postorder = c.postorder[:0]
		}
	}
	if cap(c.postorderStack) > 4096 {
		c.postorderStack = nil
	}
	if len(c.sdomStore) > 0 {
		if cap(c.sdomStore) > 4096 {
			c.sdomStore = nil
		} else {
			clear(c.sdomStore)
			c.sdomStore = c.sdomStore[:0]
		}
	}
}

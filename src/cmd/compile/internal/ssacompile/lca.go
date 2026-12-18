// Copyright 2016 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssacompile

import (
	"math/bits"

	"cmd/compile/internal/ssa"
)

// Code to compute lowest common ancestors in the dominator tree.
// https://en.wikipedia.org/wiki/Lowest_common_ancestor
// https://en.wikipedia.org/wiki/Range_minimum_query#Solution_using_constant_time_and_linearithmic_space

// lcaRange is a data structure that can compute lowest common ancestor queries
// in O(n lg n) precomputed space and O(1) time per query.
type lcaQueueEntry struct {
	bid ssa.ID // block to work on
	cid ssa.ID // child we're already working on (0 = haven't started yet)
}

type lcaRange struct {
	// Additional information about each block (indexed by block ID).
	blocks []lcaRangeBlock

	// Data structure for range minimum queries.
	// rangeMin[k][i] contains the ID of the minimum depth block
	// in the Euler tour from positions i to i+1<<k-1, inclusive.
	rangeMin [][]ssa.ID

	// Reusable backing buffers.
	tourBuf []ssa.ID
	rmqBuf  []ssa.ID
	qBuf    []lcaQueueEntry
}

type lcaRangeBlock struct {
	b          *ssa.Block
	parent     ssa.ID // parent in dominator tree.  0 = no parent (entry or unreachable)
	firstChild ssa.ID // first child in dominator tree
	sibling    ssa.ID // next child of parent
	pos        int32  // an index in the Euler tour where this block appears (any one of its occurrences)
	depth      int32  // depth in dominator tree (root=0, its children=1, etc.)
}

func makeLCArange(f *ssa.Func) *lcaRange {
	dom := f.Idom()

	var lca *lcaRange
	if f.Cache != nil {
		if cached, ok := f.Cache.LCA.(*lcaRange); ok && cached != nil {
			lca = cached
		}
	}
	if lca == nil {
		lca = &lcaRange{}
	}

	nb := f.NumBlocks()
	if cap(lca.blocks) >= nb {
		lca.blocks = lca.blocks[:nb]
		clear(lca.blocks)
	} else {
		lca.blocks = make([]lcaRangeBlock, nb)
	}
	blocks := lca.blocks

	// Build tree
	for _, b := range f.Blocks {
		blocks[b.ID].b = b
		if dom[b.ID] == nil {
			continue // entry or unreachable
		}
		parent := dom[b.ID].ID
		blocks[b.ID].parent = parent
		blocks[b.ID].sibling = blocks[parent].firstChild
		blocks[parent].firstChild = b.ID
	}

	// Compute euler tour ordering.
	// Each reachable block will appear #children+1 times in the tour.
	maxTour := nb*2 - 1
	if maxTour < 1 {
		maxTour = 1
	}
	if cap(lca.tourBuf) >= maxTour {
		lca.tourBuf = lca.tourBuf[:0]
	} else {
		lca.tourBuf = make([]ssa.ID, 0, maxTour)
	}
	tour := lca.tourBuf
	q := append(lca.qBuf[:0], lcaQueueEntry{f.Entry.ID, 0})
	for len(q) > 0 {
		n := len(q) - 1
		bid := q[n].bid
		cid := q[n].cid
		q = q[:n]

		// Add block to tour.
		blocks[bid].pos = int32(len(tour))
		tour = append(tour, bid)

		// Proceed down next child edge (if any).
		if cid == 0 {
			// This is our first visit to b. Set its depth.
			blocks[bid].depth = blocks[blocks[bid].parent].depth + 1
			// Then explore its first child.
			cid = blocks[bid].firstChild
		} else {
			// We've seen b before. Explore the next child.
			cid = blocks[cid].sibling
		}
		if cid != 0 {
			q = append(q, lcaQueueEntry{bid, cid}, lcaQueueEntry{cid, 0})
		}
	}
	lca.tourBuf = tour
	lca.qBuf = q[:0]

	// Compute fast range-minimum query data structure in a single flat backing buffer.
	levels := bits.Len64(uint64(len(tour)))
	if cap(lca.rangeMin) >= levels {
		lca.rangeMin = lca.rangeMin[:0]
	} else {
		lca.rangeMin = make([][]ssa.ID, 0, levels)
	}
	rangeMin := append(lca.rangeMin, tour) // 1-size windows are just the tour itself.
	totalRMQ := 0
	for s := 2; s < len(tour); s *= 2 {
		totalRMQ += len(tour) - s + 1
	}
	if cap(lca.rmqBuf) < totalRMQ {
		lca.rmqBuf = make([]ssa.ID, totalRMQ)
	}
	flat := lca.rmqBuf[:totalRMQ]
	off := 0
	for logS, s := 1, 2; s < len(tour); logS, s = logS+1, s*2 {
		rowLen := len(tour) - s + 1
		r := flat[off : off+rowLen]
		off += rowLen
		prev := rangeMin[logS-1]
		half := s / 2
		for i := 0; i < rowLen; i++ {
			bid := prev[i]
			bid2 := prev[i+half]
			if blocks[bid2].depth < blocks[bid].depth {
				bid = bid2
			}
			r[i] = bid
		}
		rangeMin = append(rangeMin, r)
	}
	lca.rangeMin = rangeMin

	// Retain reusable buffers on f.Cache unless this function was huge.
	if f.Cache != nil {
		if nb <= 2048 {
			f.Cache.LCA = lca
		} else {
			f.Cache.LCA = nil
		}
	}
	return lca
}

// find returns the lowest common ancestor of a and b.
func (lca *lcaRange) find(a, b *ssa.Block) *ssa.Block {
	if a == b {
		return a
	}
	// Find the positions of a and b in the Euler tour.
	p1 := lca.blocks[a.ID].pos
	p2 := lca.blocks[b.ID].pos
	if p1 > p2 {
		p1, p2 = p2, p1
	}

	// The lowest common ancestor is the minimum depth block
	// on the tour from p1 to p2.  We've precomputed minimum
	// depth blocks for powers-of-two subsequences of the tour.
	// Combine the right two precomputed values to get the answer.
	logS := uint(ssa.Log64(int64(p2 - p1)))
	bid1 := lca.rangeMin[logS][p1]
	bid2 := lca.rangeMin[logS][p2-1<<logS+1]
	if lca.blocks[bid1].depth < lca.blocks[bid2].depth {
		return lca.blocks[bid1].b
	}
	return lca.blocks[bid2].b
}

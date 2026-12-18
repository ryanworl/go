// Copyright 2019 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssa

import (
	"cmd/internal/src"
)

type xposKey struct {
	file int32
	line uint
}

type xposEntry struct {
	file int32
	line uint
	val  int32
}

// An XPosMap is a map from fileindex and line of src.XPos to int32
// (column and statement status are ignored).
type XPosMap struct {
	entries   []xposEntry
	inlineBuf [8]xposEntry
	large     map[xposKey]int32
}

// NewXPosMap constructs an empty XPosMap.
func NewXPosMap(x map[int]LineRange) *XPosMap {
	return &XPosMap{}
}

type LineRange struct {
	First, Last uint32
}

// Clear removes all data from the map while retaining storage.
func (m *XPosMap) Clear() {
	m.entries = m.entries[:0]
	if len(m.large) > 0 {
		clear(m.large)
	}
}

// Set inserts p->v into the map.
func (m *XPosMap) Set(p src.XPos, v int32) {
	f := p.FileIndex()
	l := p.Line()
	if m.large != nil {
		m.large[xposKey{f, l}] = v
		return
	}
	for i := range m.entries {
		if m.entries[i].file == f && m.entries[i].line == l {
			m.entries[i].val = v
			return
		}
	}
	if len(m.entries) < 16 {
		if m.entries == nil {
			m.entries = m.inlineBuf[:0]
		}
		m.entries = append(m.entries, xposEntry{file: f, line: l, val: v})
		return
	}
	m.large = make(map[xposKey]int32, 32)
	for _, e := range m.entries {
		m.large[xposKey{e.file, e.line}] = e.val
	}
	m.entries = m.entries[:0]
	m.large[xposKey{f, l}] = v
}

// Get returns the int32 associated with the file index and line of p.
func (m *XPosMap) Get(p src.XPos) (int32, bool) {
	f := p.FileIndex()
	l := p.Line()
	if m.large != nil {
		v, ok := m.large[xposKey{f, l}]
		return v, ok
	}
	for i := range m.entries {
		if m.entries[i].file == f && m.entries[i].line == l {
			return m.entries[i].val, true
		}
	}
	return 0, false
}

// Add adds p to m, treating m as a set instead of as a map.
func (m *XPosMap) Add(p src.XPos) {
	m.Set(p, 0)
}

// Contains returns whether the file index and line of p are in m.
func (m *XPosMap) Contains(p src.XPos) bool {
	_, ok := m.Get(p)
	return ok
}

// Remove removes the file index and line for p from m.
func (m *XPosMap) Remove(p src.XPos) {
	f := p.FileIndex()
	l := p.Line()
	if m.large != nil {
		delete(m.large, xposKey{f, l})
		return
	}
	for i := range m.entries {
		if m.entries[i].file == f && m.entries[i].line == l {
			last := len(m.entries) - 1
			m.entries[i] = m.entries[last]
			m.entries = m.entries[:last]
			return
		}
	}
}

// ForeachEntry applies fn to each (fileindex, line, value) triple in m.
func (m *XPosMap) ForeachEntry(fn func(j int32, l uint, v int32)) {
	if m.large != nil {
		for k, v := range m.large {
			fn(k.file, k.line, v)
		}
		return
	}
	for _, e := range m.entries {
		fn(e.file, e.line, e.val)
	}
}

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build amd64 || arm64 || 386 || arm || loong64 || riscv64 || ppc64le || wasm

package flate

import "unsafe"

type indexer interface {
	int | int8 | int16 | int32 | int64 | uint | uint8 | uint16 | uint32 | uint64
}

// loadLE8 will load from b at index i.
func loadLE8[I indexer](b []byte, i I) byte {
	return b[i]
}

// loadLE32 will load from b at index i.
func loadLE32[I indexer](b []byte, i I) uint32 {
	if uint(len(b)) < 4 || uint(i) > uint(len(b)-4) {
		_ = b[len(b)]
	}
	return *(*uint32)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), uint(i)))
}

// loadLE64 will load from b at index i.
func loadLE64[I indexer](b []byte, i I) uint64 {
	if uint(len(b)) < 8 || uint(i) > uint(len(b)-8) {
		_ = b[len(b)]
	}
	return *(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), uint(i)))
}

// storeLE64 will store v at start of b.
func storeLE64(b []byte, v uint64) {
	_ = b[7] // early bounds check to guarantee safety of writes below
	b[0] = byte(v)
	b[1] = byte(v >> 8)
	b[2] = byte(v >> 16)
	b[3] = byte(v >> 24)
	b[4] = byte(v >> 32)
	b[5] = byte(v >> 40)
	b[6] = byte(v >> 48)
	b[7] = byte(v >> 56)
}

// storeLE64Buf stores v into w.bytes at uint8 offset n.
// Since len(*b) >= 256+7 = 263 and n <= 255, n+8 <= len(*b) always holds.
func storeLE64Buf(b *[(bufferFlushSize + 7 + 8 + 7) &^ 7]byte, n uint8, v uint64) {
	*(*uint64)(unsafe.Add(unsafe.Pointer(&b[0]), uint(n))) = v
}

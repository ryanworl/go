// Copyright 2019 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build unix

package ld

import (
	"runtime"
	"syscall"
)

// Mmap maps the output file with the given size. It unmaps the old mapping
// if it is already mapped. It also flushes any in-heap data to the new
// mapping.
// AllocAnon backs OutBuf with an anonymous mapping on Linux so parallel Asmb
// writes avoid kernel filesystem page-cache spinlock contention, and writes
// out.buf + out.heap sequentially on Close. On other OSes it delegates to Mmap.
func (out *OutBuf) AllocAnon(filesize uint64) error {
	if runtime.GOOS != "linux" || filesize == 0 {
		return out.Mmap(filesize)
	}
	if int(filesize) < 0 || uint64(int(filesize)) != filesize {
		return out.Mmap(filesize)
	}
	old := out.buf
	oldlen := len(old)
	buf, err := syscall.Mmap(-1, 0, int(filesize), syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_PRIVATE|syscall.MAP_ANONYMOUS)
	if err != nil {
		return out.Mmap(filesize)
	}
	if uint64(oldlen+len(out.heap)) > filesize {
		syscall.Munmap(buf)
		panic("mmap size too small")
	}
	if oldlen != 0 {
		copy(buf, old)
		syscall.Munmap(old)
	}
	copy(buf[oldlen:], out.heap)
	out.heap = out.heap[:0]
	out.buf = buf
	out.isAnon = true
	return nil
}

func (out *OutBuf) Mmap(filesize uint64) (err error) {
	if out.isAnon {
		return out.AllocAnon(filesize)
	}
	oldlen := len(out.buf)
	if oldlen != 0 {
		out.munmap()
	}

	for {
		if err = out.fallocate(filesize); err != syscall.EINTR {
			break
		}
	}
	if err != nil {
		// Some file systems do not support fallocate. We ignore that error as linking
		// can still take place, but you might SIGBUS when you write to the mmapped
		// area.
		if err != syscall.ENOTSUP && err != syscall.EOPNOTSUPP && err != syscall.EPERM && err != errNoFallocate {
			return err
		}
	}
	err = out.f.Truncate(int64(filesize))
	if err != nil {
		Exitf("resize output file failed: %v", err)
	}
	out.buf, err = syscall.Mmap(int(out.f.Fd()), 0, int(filesize), syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_SHARED|syscall.MAP_FILE)
	if err != nil {
		return err
	}

	// copy heap to new mapping
	if uint64(oldlen+len(out.heap)) > filesize {
		panic("mmap size too small")
	}
	copy(out.buf[oldlen:], out.heap)
	out.heap = out.heap[:0]
	return nil
}

func (out *OutBuf) munmap() {
	if out.buf == nil {
		return
	}
	syscall.Munmap(out.buf)
	out.buf = nil
}

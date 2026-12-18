// Copyright 2015 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssacompile

import (
	"cmd/compile/internal/ssa"
	"cmd/compile/internal/ssa/rewrite/divisible"
	"cmd/compile/internal/ssa/rewrite/divmod"
	"cmd/compile/internal/ssa/rewrite/generic"
	"cmd/compile/internal/ssa/ssaop"
)

var (
	divisibleOpMask = makeRewriteOpMask(
		ssaop.OpEq8, ssaop.OpEq16, ssaop.OpEq32, ssaop.OpEq64,
		ssaop.OpNeq8, ssaop.OpNeq16, ssaop.OpNeq32, ssaop.OpNeq64,
	)
	divmodOpMask = makeRewriteOpMask(
		ssaop.OpDiv8, ssaop.OpDiv8u, ssaop.OpDiv16, ssaop.OpDiv16u,
		ssaop.OpDiv32, ssaop.OpDiv32u, ssaop.OpDiv64, ssaop.OpDiv64u,
	)
	decOpMask = makeRewriteOpMask(
		ssaop.OpArrayMake1, ssaop.OpArraySelect,
		ssaop.OpComplexImag, ssaop.OpComplexReal,
		ssaop.OpIData, ssaop.OpIMake, ssaop.OpITab,
		ssaop.OpLoad,
		ssaop.OpSliceCap, ssaop.OpSliceLen, ssaop.OpSlicePtr, ssaop.OpSlicePtrUnchecked,
		ssaop.OpStore,
		ssaop.OpStringLen, ssaop.OpStringPtr,
		ssaop.OpStructMake, ssaop.OpStructSelect,
	)
)

// machine-independent optimization.
func opt(f *ssa.Func) {
	applyRewrite(f, generic.RewriteBlock, generic.RewriteValue, ssa.RemoveDeadValues)
}

func divisiblePass(f *ssa.Func) {
	applyRewriteFiltered(f, nil, divisible.RewriteValue, &divisibleOpMask, ssa.RemoveDeadValues)
}

func divmodPass(f *ssa.Func) {
	applyRewriteFiltered(f, nil, divmod.RewriteValue, &divmodOpMask, ssa.RemoveDeadValues)
}

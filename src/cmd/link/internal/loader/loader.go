// Copyright 2019 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package loader

import (
	"bytes"
	"cmd/internal/bio"
	"cmd/internal/goobj"
	"cmd/internal/obj"
	"cmd/internal/objabi"
	"cmd/internal/sys"
	"cmd/link/internal/sym"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"internal/abi"
	"internal/buildcfg"
	"io"
	"iter"
	"log"
	"math/bits"
	"os"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
)

var _ = fmt.Print

// Sym encapsulates a global symbol index, used to identify a specific
// Go symbol. The 0-valued Sym is corresponds to an invalid symbol.
type Sym = sym.LoaderSym

// Relocs encapsulates the set of relocations on a given symbol; an
// instance of this type is returned by the Loader Relocs() method.
type Relocs struct {
	rs []goobj.Reloc

	li uint32   // local index of symbol whose relocs we're examining
	r  *oReader // object reader for containing package
	l  *Loader  // loader
}

// ExtReloc contains the payload for an external relocation.
type ExtReloc struct {
	Xsym Sym
	Xadd int64
	Type objabi.RelocType
	Size uint8
}

// Reloc holds a "handle" to access a relocation record from an
// object file.
type Reloc struct {
	*goobj.Reloc
	r *oReader
	l *Loader
}

func (rel Reloc) Type() objabi.RelocType     { return objabi.RelocType(rel.Reloc.Type()) &^ objabi.R_WEAK }
func (rel Reloc) Weak() bool                 { return objabi.RelocType(rel.Reloc.Type())&objabi.R_WEAK != 0 }
func (rel Reloc) SetType(t objabi.RelocType) { rel.Reloc.SetType(uint16(t)) }
func (rel Reloc) Sym() Sym                   { return rel.l.resolve(rel.r, rel.Reloc.Sym()) }

// FastSym resolves self-package and cross-package symbol references inline without a call.
// It returns 0 when slow-path resolution (external, builtin, or invalid) is needed.
func (rel Reloc) FastSym() Sym {
	return rel.l.resolveFast(rel.r, rel.Reloc.Sym())
}
func (rel Reloc) SetSym(s Sym)               { rel.Reloc.SetSym(goobj.SymRef{PkgIdx: 0, SymIdx: uint32(s)}) }
func (rel Reloc) IsMarker() bool             { return rel.Siz() == 0 }

// Aux holds a "handle" to access an aux symbol record from an
// object file.
type Aux struct {
	*goobj.Aux
	r *oReader
	l *Loader
}

func (a Aux) Sym() Sym { return a.l.resolve(a.r, a.Aux.Sym()) }

// oReader is a wrapper type of obj.Reader, along with some
// extra information.
type oReader struct {
	*goobj.Reader
	unit         *sym.CompilationUnit
	version      int // version of static symbol
	pkgprefix    string
	syms         []Sym    // Sym's global index, indexed by local index
	pkg          []uint32 // indices of referenced package by PkgIdx (index into loader.objs array)
	ndef         int       // cache goobj.Reader.NSym()
	nhashed64def int       // cache goobj.Reader.NHashed64Def()
	nhasheddef   int       // cache goobj.Reader.NHashedDef()
	objidx       uint32    // index of this reader in the objs slice
	selfOffs     [5]uint32 // offsets into syms indexed by PkgIdx - PkgIdxSelf
}

// Total number of defined symbols (package symbols, hashed symbols, and
// non-package symbols).
func (r *oReader) NAlldef() int { return r.ndef + r.nhashed64def + r.nhasheddef + r.NNonpkgdef() }

// whether the symbol at local index li is a content hashed symbol
func (r *oReader) IsContentHashed(li uint32) bool {
	start := uint32(r.ndef + r.nhashed64def)
	end := start + uint32(r.nhasheddef)
	return start <= li && li < end
}

// objSym represents a symbol in an object file. It is a tuple of
// the object and the symbol's local index.
// For external symbols, objidx is the index of l.extReader (extObj),
// s is its index into the payload array.
// {0, 0} represents the nil symbol.
type objSym struct {
	objidx uint32 // index of the object (in l.objs array)
	s      uint32 // local index
}

type nameVer struct {
	name string
	v    int
}

type Bitmap []uint32

// set the i-th bit.
func (bm Bitmap) Set(i Sym) {
	n, r := uint(i)/32, uint(i)%32
	bm[n] |= 1 << r
}

// unset the i-th bit.
func (bm Bitmap) Unset(i Sym) {
	n, r := uint(i)/32, uint(i)%32
	bm[n] &^= (1 << r)
}

// whether the i-th bit is set.
func (bm Bitmap) Has(i Sym) bool {
	n, r := uint(i)/32, uint(i)%32
	return bm[n]&(1<<r) != 0
}

// return current length of bitmap in bits.
func (bm Bitmap) Len() int {
	return len(bm) * 32
}

// return the number of bits set.
func (bm Bitmap) Count() int {
	s := 0
	for _, x := range bm {
		s += bits.OnesCount32(x)
	}
	return s
}

func MakeBitmap(n int) Bitmap {
	return make(Bitmap, (n+31)/32)
}

// growBitmap insures that the specified bitmap has enough capacity,
// reallocating (doubling the size) if needed.
func growBitmap(reqLen int, b Bitmap) Bitmap {
	curLen := b.Len()
	if reqLen > curLen {
		reqWords := (reqLen + 32) / 32
		if reqWords <= cap(b) {
			return b[:reqWords]
		}
		newCap := reqWords + max(reqWords/4, 256)
		nb := make(Bitmap, reqWords, newCap)
		copy(nb, b)
		return nb
	}
	return b
}

type symAndSize struct {
	sym  Sym
	size uint32
}

// A Loader loads new object files and resolves indexed symbol references.
//
// Notes on the layout of global symbol index space:
//
//   - Go object files are read before host object files; each Go object
//     read adds its defined package symbols to the global index space.
//     Nonpackage symbols are not yet added.
//
//   - In loader.LoadNonpkgSyms, add non-package defined symbols and
//     references in all object files to the global index space.
//
//   - Host object file loading happens; the host object loader does a
//     name/version lookup for each symbol it finds; this can wind up
//     extending the external symbol index space range. The host object
//     loader stores symbol payloads in loader.payloads using SymbolBuilder.
//
//   - Each symbol gets a unique global index. For duplicated and
//     overwriting/overwritten symbols, the second (or later) appearance
//     of the symbol gets the same global index as the first appearance.
type Loader struct {
	objs        []*oReader
	extStart    Sym   // from this index on, the symbols are externally defined
	builtinSyms []Sym // global index of builtin symbols

	objSyms []objSym // global index mapping to local index

	symsByName    [2][nNameShards]map[string]Sym // sharded symbol name maps for ABI0 and ABIInternal
	extStaticSyms map[nameVer]Sym   // externally defined static symbols, keyed by name

	extReader    *oReader // a dummy oReader, for external symbols
	payloadBatch []extSymPayload
	payloads     []*extSymPayload // contents of linker-materialized external syms
	values       []int64          // symbol values, indexed by global sym index

	sects    []*sym.Section // sections
	symSects []uint16       // symbol's section, index to sects array

	align []uint8 // symbol 2^N alignment, indexed by global index

	deferReturnTramp map[Sym]bool // whether the symbol is a trampoline of a deferreturn call

	objByPkg map[string]uint32 // map package path to the index of its Go object reader

	anonVersion int // most recently assigned ext static sym pseudo-version

	// Bitmaps and other side structures used to store data used to store
	// symbol flags/attributes; these are to be accessed via the
	// corresponding loader "AttrXXX" and "SetAttrXXX" methods. Please
	// visit the comments on these methods for more details on the
	// semantics / interpretation of the specific flags or attribute.
	attrReachable        Bitmap // reachable symbols, indexed by global index
	attrOnList           Bitmap // "on list" symbols, indexed by global index
	attrLocal            Bitmap // "local" symbols, indexed by global index
	attrNotInSymbolTable Bitmap // "not in symtab" symbols, indexed by global idx
	attrUsedInIface      Bitmap // "used in interface" symbols, indexed by global idx
	attrSpecial          Bitmap // "special" frame symbols, indexed by global idx
	attrVisibilityHidden Bitmap // hidden symbols, indexed by ext sym index
	attrDuplicateOK      Bitmap // dupOK symbols, indexed by ext sym index
	attrShared           Bitmap // shared symbols, indexed by ext sym index
	attrExternal         Bitmap // external symbols, indexed by ext sym index
	generatedSyms        Bitmap // symbols that generate their content, indexed by ext sym idx

	attrReadOnly         map[Sym]bool     // readonly data for this sym
	attrCgoExportDynamic map[Sym]struct{} // "cgo_export_dynamic" symbols
	attrCgoExportStatic  map[Sym]struct{} // "cgo_export_static" symbols

	// Outer and Sub relations for symbols.
	outer []Sym // indexed by global index
	sub   map[Sym]Sym

	dynimplib     map[Sym]string      // stores Dynimplib symbol attribute
	dynimpvers    map[Sym]string      // stores Dynimpvers symbol attribute
	localentry    map[Sym]uint8       // stores Localentry symbol attribute
	extname       map[Sym]string      // stores Extname symbol attribute
	elfType       map[Sym]elf.SymType // stores elf type symbol property
	elfSym        []int32             // stores elf sym symbol property (lazy)
	loadingSyms   bool                // defer values/outer growth while LoadSyms is running
	localElfSym   map[Sym]int32       // stores "local" elf sym symbol property
	symPkg        map[Sym]string      // stores package for symbol, or library for shlib-derived syms
	plt           map[Sym]int32       // stores dynimport for pe objects
	got           map[Sym]int32       // stores got for pe objects
	dynid         map[Sym]int32       // stores Dynid for symbol
	weakBinding   map[Sym]bool        // stores whether a symbol has a weak binding
	contentHashed map[Sym]bool        // whether a symbol is a content hashed symbol, for external symbol only

	relocVariant map[relocId]sym.RelocVariant // stores variant relocs

	// Used to implement field tracking; created during deadcode if
	// field tracking is enabled. Reachparent[K] contains the index of
	// the symbol that triggered the marking of symbol K as live.
	Reachparent []Sym

	// CgoExports records cgo-exported symbols by SymName.
	CgoExports map[string]Sym

	WasmExports []Sym

	// sizeFixups records symbols that we need to fix up the size
	// after loading. It is very rarely needed, only for a DATA symbol
	// and a BSS symbol with the same name, and the BSS symbol has
	// larger size.
	sizeFixups []symAndSize

	flags uint32

	strictDupMsgs int // number of strict-dup warning/errors, when FlagStrictDups is enabled

	errorReporter *ErrorReporter

	npkgsyms    int // number of package symbols, for accounting
	nhashedsyms int // number of hashed symbols, for accounting
}

const (
	pkgDef = iota
	hashed64Def
	hashedDef
	nonPkgDef
	nonPkgRef
)

// objidx
const (
	nilObj = iota
	extObj
	goObjStart
)

// extSymPayload holds the payload (data + relocations) for linker-synthesized
// external symbols (note that symbol value is stored in a separate slice).
type extSymPayload struct {
	name   string // TODO: would this be better as offset into str table?
	size   int64
	ver    int
	kind   sym.SymKind
	objidx uint32 // index of original object if sym made by cloneToExternal
	relocs []goobj.Reloc
	data   []byte
	auxs   []goobj.Aux
}

const (
	// Loader.flags
	FlagStrictDups = 1 << iota
	FlagCheckLinkname
)

const nNameShards = 8

func nameShard(name string) uint32 {
	n := len(name)
	if n == 0 {
		return 0
	}
	h := uint32(n)*0x9e3779b1 ^ uint32(name[n-1])*0x85ebca6b ^ uint32(name[n>>1])*0xc2b2ae35 ^ uint32(name[n>>2])*0x27d4eb2f
	return (h ^ (h >> 16)) & (nNameShards - 1)
}

func NewLoader(flags uint32, reporter *ErrorReporter) *Loader {
	nbuiltin := goobj.NBuiltin()
	extReader := &oReader{objidx: extObj}
	var symsByName [2][nNameShards]map[string]Sym
	for sh := 0; sh < nNameShards; sh++ {
		symsByName[0][sh] = make(map[string]Sym, 80000/nNameShards)
		symsByName[1][sh] = make(map[string]Sym, 50000/nNameShards)
	}
	ldr := &Loader{
		objs:                 []*oReader{nil, extReader}, // reserve index 0 for nil symbol, 1 for external symbols
		objSyms:              make([]objSym, 1, 1),       // This will get overwritten later.
		extReader:            extReader,
		symsByName:           symsByName,
		objByPkg:             make(map[string]uint32),
		sub:                  make(map[Sym]Sym),
		dynimplib:            make(map[Sym]string),
		dynimpvers:           make(map[Sym]string),
		localentry:           make(map[Sym]uint8),
		extname:              make(map[Sym]string),
		attrReadOnly:         make(map[Sym]bool),
		elfType:              make(map[Sym]elf.SymType),
		localElfSym:          make(map[Sym]int32),
		symPkg:               make(map[Sym]string),
		plt:                  make(map[Sym]int32),
		got:                  make(map[Sym]int32),
		dynid:                make(map[Sym]int32),
		weakBinding:          make(map[Sym]bool),
		attrCgoExportDynamic: make(map[Sym]struct{}),
		attrCgoExportStatic:  make(map[Sym]struct{}),
		deferReturnTramp:     make(map[Sym]bool),
		contentHashed:        make(map[Sym]bool),
		extStaticSyms:        make(map[nameVer]Sym),
		builtinSyms:          make([]Sym, nbuiltin),
		flags:                flags,
		errorReporter:        reporter,
		sects:                []*sym.Section{nil}, // reserve index 0 for nil section
	}
	reporter.ldr = ldr
	return ldr
}

// Add object file r
func (l *Loader) addObj(pkg string, r *oReader) {
	pkg = objabi.PathToPrefix(pkg) // the object file contains escaped package path
	if _, ok := l.objByPkg[pkg]; !ok {
		l.objByPkg[pkg] = r.objidx
	}
	l.objs = append(l.objs, r)
}

// Add a symbol from an object file, return the global index.
// If the symbol already exist, it returns the index of that symbol.
func (st *loadState) addSym(name string, ver int, r *oReader, li uint32, kind int, osym *goobj.Sym) Sym {
	l := st.l
	if l.extStart != 0 {
		panic("addSym called after external symbol is created")
	}
	i := Sym(len(l.objSyms))
	if int(i) != len(l.objSyms) { // overflow
		panic("too many symbols")
	}
	if name == "" && kind != hashed64Def && kind != hashedDef {
		l.objSyms = append(l.objSyms, objSym{r.objidx, li})
		return i // unnamed aux symbol
	}
	if ver == r.version {
		// Static symbol. Add its global index but don't
		// add to name lookup table, as it cannot be
		// referenced by name.
		l.objSyms = append(l.objSyms, objSym{r.objidx, li})
		return i
	}
	switch kind {
	case pkgDef:
		// Defined package symbols cannot be dup to each other.
		// We load all the package symbols first, so we don't need
		// to check dup here.
		// We still add it to the lookup table, as it may still be
		// referenced by name (e.g. through linkname).
		l.symsByName[ver][nameShard(name)][name] = i
		l.objSyms = append(l.objSyms, objSym{r.objidx, li})
		return i
	case hashed64Def:
		return st.addHashed64Sym(r, li, osym.Siz())
	case hashedDef:
		return st.addHashedSym(r, li, osym.Siz())
	}

	// Non-package (named) symbol.
	// Check if it already exists.
	oldi, existed := l.symsByName[ver][nameShard(name)][name]
	if !existed {
		l.symsByName[ver][nameShard(name)][name] = i
		l.objSyms = append(l.objSyms, objSym{r.objidx, li})
		return i
	}
	// symbol already exists
	// Fix for issue #47185 -- given two dupok or BSS symbols with
	// different sizes, favor symbol with larger size. See also
	// issue #46653 and #72032.
	sz := int64(osym.Siz())
	oldr, oldli := l.toLocal(oldi)
	oldsym := oldr.Sym(oldli)
	oldsz := int64(oldsym.Siz())
	if osym.Dupok() {
		if oldsym.Dupok() {
			// Two definitions that differ in weakness are expected to
			// differ in content: the descriptor of a noalg type leaves out
			// the type's hash and equality algorithms, and says so in its
			// TFlag. Only report duplicates that are meant to match.
			if l.flags&FlagStrictDups != 0 && oldsym.WeakDef() == osym.WeakDef() {
				l.checkdup(name, r, li, oldi)
			}
			// A definition that is not marked weak wins over one that is,
			// whatever their sizes. cmd/compile marks the descriptor of a
			// noalg type weak: it describes the same type as a descriptor
			// emitted by a package that does need the type's hash and
			// equality algorithms, but leaves those out, so the other one
			// has to win.
			if oldsym.WeakDef() != osym.WeakDef() {
				if oldsym.WeakDef() {
					// new symbol overwrites old symbol.
					l.objSyms[oldi] = objSym{r.objidx, li}
				}
			} else if oldsz < sz {
				// new symbol overwrites old symbol.
				l.objSyms[oldi] = objSym{r.objidx, li}
			}
		}
		return oldi
	}
	if oldsym.Dupok() {
		// oldsym is Dupok, new is not.
		// new symbol overwrites old symbol.
		l.objSyms[oldi] = objSym{r.objidx, li}
		return oldi
	}
	// If one is a DATA symbol (i.e. has content, DataSize != 0,
	// including RODATA) and the other is BSS, the one with content wins.
	// If both are BSS, the one with larger size wins.
	//
	// For a special case, we allow a TEXT symbol overwrites a BSS symbol
	// even if the BSS symbol has larger size. This is because there is
	// code like below to take the address of a function
	//
	//	//go:linkname fn
	//	var fn uintptr
	//	var fnAddr = uintptr(unsafe.Pointer(&fn))
	//
	// TODO: maybe limit this case to just pointer sized variable?
	//
	// In summary, the "overwrite" variable and the final result are
	//
	// new sym       old sym       result
	// -------------------------------------------------------
	// TEXT          BSS           new wins
	// DATA          DATA          ERROR
	// DATA lg/eq    BSS  sm/eq    new wins
	// DATA small    BSS  large    merge: new with larger size
	// BSS  large    DATA small    merge: old with larger size
	// BSS  large    BSS  small    new wins
	// BSS  sm/eq    D/B  lg/eq    old wins
	// BSS           TEXT          old wins
	oldtyp := sym.AbiSymKindToSymKind[objabi.SymKind(oldsym.Type())]
	newtyp := sym.AbiSymKindToSymKind[objabi.SymKind(osym.Type())]
	newIsText := newtyp.IsText()
	oldHasContent := oldr.DataSize(oldli) != 0
	newHasContent := r.DataSize(li) != 0
	oldIsBSS := oldtyp.IsData() && !oldHasContent
	newIsBSS := newtyp.IsData() && !newHasContent
	switch {
	case newIsText && oldIsBSS,
		newHasContent && oldIsBSS,
		newIsBSS && oldIsBSS && sz > oldsz:
		// new symbol overwrites old symbol.
		l.objSyms[oldi] = objSym{r.objidx, li}
		if oldsz > sz {
			// If the BSS symbol has a larger size, expand the data
			// symbol's size so access from the BSS side cannot overrun.
			// It is hard to modify the symbol size until all Go objects
			// (potentially read-only) are loaded, so we record it in
			// a fixup table and apply them later. This is very rare.
			// One case is a global variable with a Go declaration and an
			// assembly definition, which typically have the same size,
			// but in ASAN mode the Go declaration has a larger size due
			// to the inserted red zone.
			l.sizeFixups = append(l.sizeFixups, symAndSize{oldi, uint32(oldsz)})
		}
	case newIsBSS:
		// old win, just ignore the new symbol.
		if sz > oldsz {
			// See the comment above for sizeFixups.
			l.sizeFixups = append(l.sizeFixups, symAndSize{oldi, uint32(sz)})
		}
	default:
		log.Fatalf("duplicated definition of symbol %s, from %s (type %s size %d) and %s (type %s size %d)", name, r.unit.Lib.Pkg, newtyp, sz, oldr.unit.Lib.Pkg, oldtyp, oldsz)
	}
	return oldi
}

// newExtSym creates a new external sym with the specified
// name/version.
func (l *Loader) newExtSym(name string, ver int) Sym {
	i := Sym(len(l.objSyms))
	if int(i) != len(l.objSyms) { // overflow
		panic("too many symbols")
	}
	if l.extStart == 0 {
		l.extStart = i
	}
	if !l.loadingSyms {
		l.growValues(int(i) + 1)
		l.growOuter(int(i) + 1)
	}
	l.growAttrBitmaps(int(i) + 1)
	pi := l.newPayload(name, ver)
	l.objSyms = append(l.objSyms, objSym{l.extReader.objidx, uint32(pi)})
	l.extReader.syms = append(l.extReader.syms, i)
	return i
}

// LookupOrCreateSym looks up the symbol with the specified name/version,
// returning its Sym index if found. If the lookup fails, a new external
// Sym will be created, entered into the lookup tables, and returned.
func (l *Loader) LookupOrCreateSym(name string, ver int) Sym {
	i := l.Lookup(name, ver)
	if i != 0 {
		return i
	}
	i = l.newExtSym(name, ver)
	static := ver >= sym.SymVerStatic || ver < 0
	if static {
		l.extStaticSyms[nameVer{name, ver}] = i
	} else {
		l.symsByName[ver][nameShard(name)][name] = i
	}
	return i
}

// AddCgoExport records a cgo-exported symbol in l.CgoExports.
// This table is used to identify the correct Go symbol ABI to use
// to resolve references from host objects (which don't have ABIs).
func (l *Loader) AddCgoExport(s Sym) {
	if l.CgoExports == nil {
		l.CgoExports = make(map[string]Sym)
	}
	l.CgoExports[l.SymName(s)] = s
}

// LookupOrCreateCgoExport is like LookupOrCreateSym, but if ver
// indicates a global symbol, it uses the CgoExport table to determine
// the appropriate symbol version (ABI) to use. ver must be either 0
// or a static symbol version.
func (l *Loader) LookupOrCreateCgoExport(name string, ver int) Sym {
	if ver >= sym.SymVerStatic {
		return l.LookupOrCreateSym(name, ver)
	}
	if ver != 0 {
		panic("ver must be 0 or a static version")
	}
	// Look for a cgo-exported symbol from Go.
	if s, ok := l.CgoExports[name]; ok {
		return s
	}
	// Otherwise, this must just be a symbol in the host object.
	// Create a version 0 symbol for it.
	return l.LookupOrCreateSym(name, 0)
}

func (l *Loader) IsExternal(i Sym) bool {
	return l.objSyms[i].objidx == extObj
}

func (l *Loader) isExtReader(r *oReader) bool {
	return r == l.extReader
}

// For external symbol, return its index in the payloads array.
// XXX result is actually not a global index. We (ab)use the Sym type
// so we don't need conversion for accessing bitmaps.
func (l *Loader) extIndex(i Sym) Sym {
	_, li := l.toLocal(i)
	return Sym(li)
}

// Get a new payload for external symbol, return its index in
// the payloads array.
func (l *Loader) newPayload(name string, ver int) int {
	pi := len(l.payloads)
	pp := l.allocPayload()
	pp.name = name
	pp.ver = ver
	l.payloads = append(l.payloads, pp)
	l.growExtAttrBitmaps()
	return pi
}

// getPayload returns a pointer to the extSymPayload struct for an
// external symbol if the symbol has a payload. Will panic if the
// symbol in question is bogus (zero or not an external sym).
func (l *Loader) getPayload(i Sym) *extSymPayload {
	if !l.IsExternal(i) {
		panic(fmt.Sprintf("bogus symbol index %d in getPayload", i))
	}
	pi := l.extIndex(i)
	return l.payloads[pi]
}

// allocPayload allocates a new payload.
func (l *Loader) allocPayload() *extSymPayload {
	batch := l.payloadBatch
	if len(batch) == 0 {
		batch = make([]extSymPayload, 1000)
	}
	p := &batch[0]
	l.payloadBatch = batch[1:]
	return p
}

func (ms *extSymPayload) Grow(siz int64) {
	if int64(int(siz)) != siz {
		log.Fatalf("symgrow size %d too long", siz)
	}
	if int64(len(ms.data)) >= siz {
		return
	}
	cl := len(ms.data)
	need := int(siz) - cl
	if cap(ms.data) < int(siz) {
		ms.data = slices.Grow(ms.data, need+1)
	}
	ms.data = ms.data[:siz]
	clear(ms.data[cl:])
}

// Convert a local index to a global index.
func (l *Loader) toGlobal(r *oReader, i uint32) Sym {
	return r.syms[i]
}

// Convert a global index to a local index.
func (l *Loader) toLocal(i Sym) (*oReader, uint32) {
	return l.objs[l.objSyms[i].objidx], l.objSyms[i].s
}

// resolveFast resolves self-package and cross-package references inline.
// It returns 0 when slow-path resolution is needed.
func (l *Loader) resolveFast(r *oReader, s goobj.SymRef) Sym {
	p := s.PkgIdx
	if idx := p - goobj.PkgIdxSelf; idx <= 4 && idx != goobj.PkgIdxBuiltin-goobj.PkgIdxSelf {
		return r.syms[s.SymIdx+r.selfOffs[idx]]
	}
	if p-1 < goobj.PkgIdxSelf-1 {
		return l.objs[r.pkg[p]].syms[s.SymIdx]
	}
	return 0
}

// Resolve a local symbol reference. Return global index.
func (l *Loader) resolve(r *oReader, s goobj.SymRef) Sym {
	if sym := l.resolveFast(r, s); sym != 0 {
		return sym
	}
	return l.resolveSlow(r, s)
}

//go:noinline
func (l *Loader) resolveSlow(r *oReader, s goobj.SymRef) Sym {
	switch s.PkgIdx {
	case goobj.PkgIdxInvalid:
		// {0, X} with non-zero X is never a valid sym reference from a Go object.
		// We steal this space for symbol references from external objects.
		// In this case, X is just the global index.
		if l.isExtReader(r) {
			return Sym(s.SymIdx)
		}
		if s.SymIdx != 0 {
			panic("bad sym ref")
		}
		return 0
	case goobj.PkgIdxBuiltin:
		if bi := l.builtinSyms[s.SymIdx]; bi != 0 {
			return bi
		}
		l.reportMissingBuiltin(int(s.SymIdx), r.unit.Lib.Pkg)
		return 0
	default:
		return l.objs[r.pkg[s.PkgIdx]].syms[s.SymIdx]
	}
}

// reportMissingBuiltin issues an error in the case where we have a
// relocation against a runtime builtin whose definition is not found
// when the runtime package is built. The canonical example is
// "runtime.racefuncenter" -- currently if you do something like
//
//	go build -gcflags=-race myprogram.go
//
// the compiler will insert calls to the builtin runtime.racefuncenter,
// but the version of the runtime used for linkage won't actually contain
// definitions of that symbol. See issue #42396 for details.
//
// As currently implemented, this is a fatal error. This has drawbacks
// in that if there are multiple missing builtins, the error will only
// cite the first one. On the plus side, terminating the link here has
// advantages in that we won't run the risk of panics or crashes later
// on in the linker due to R_CALL relocations with 0-valued target
// symbols.
func (l *Loader) reportMissingBuiltin(bsym int, reflib string) {
	bname, _ := goobj.BuiltinName(bsym)
	log.Fatalf("reference to undefined builtin %q from package %q",
		bname, reflib)
}

// Look up a symbol by name, return global index, or 0 if not found.
// This is more like Syms.ROLookup than Lookup -- it doesn't create
// new symbol.
func (l *Loader) Lookup(name string, ver int) Sym {
	if ver >= sym.SymVerStatic || ver < 0 {
		return l.extStaticSyms[nameVer{name, ver}]
	}
	return l.symsByName[ver][nameShard(name)][name]
}

// Check that duplicate symbols have same contents.
func (l *Loader) checkdup(name string, r *oReader, li uint32, dup Sym) {
	rdup, ldup := l.toLocal(dup)
	l.checkdupObj(name, r, li, rdup, ldup)
}

func (l *Loader) checkdupObj(name string, r *oReader, li uint32, rdup *oReader, ldup uint32) {
	p := r.Data(li)
	pdup := rdup.Data(ldup)
	reason := "same length but different contents"
	if len(p) != len(pdup) {
		reason = fmt.Sprintf("new length %d != old length %d", len(p), len(pdup))
	} else if bytes.Equal(p, pdup) {
		// For BSS symbols, we need to check size as well, see issue 46653.
		szdup := int64(rdup.Sym(ldup).Siz())
		sz := int64(r.Sym(li).Siz())
		if szdup == sz {
			return
		}
		reason = fmt.Sprintf("different sizes: new size %d != old size %d",
			sz, szdup)
	}
	fmt.Fprintf(os.Stderr, "cmd/link: while reading object for '%v': duplicate symbol '%s', previous def at '%v', with mismatched payload: %s\n", r.unit.Lib, name, rdup.unit.Lib, reason)

	// For the moment, allow DWARF subprogram DIEs for
	// auto-generated wrapper functions. What seems to happen
	// here is that we get different line numbers on formal
	// params; I am guessing that the pos is being inherited
	// from the spot where the wrapper is needed.
	allowed := strings.HasPrefix(name, "go:info.go.interface") ||
		strings.HasPrefix(name, "go:info.go.builtin") ||
		strings.HasPrefix(name, "go:debuglines")
	if !allowed {
		l.strictDupMsgs++
	}
}

func (l *Loader) NStrictDupMsgs() int { return l.strictDupMsgs }

// Number of total symbols.
func (l *Loader) NSym() int {
	return len(l.objSyms)
}

// Number of defined Go symbols.
func (l *Loader) NDef() int {
	return int(l.extStart)
}

// Number of reachable symbols.
func (l *Loader) NReachableSym() int {
	return l.attrReachable.Count()
}

// Returns the name of the i-th symbol.
func (l *Loader) SymName(i Sym) string {
	os := l.objSyms[i]
	if os.objidx == extObj {
		return l.payloads[os.s].name
	}
	r := l.objs[os.objidx]
	if r == nil {
		return "?"
	}
	return r.Sym(os.s).Name(r.Reader)
}

// Returns the version of the i-th symbol.
func (l *Loader) SymVersion(i Sym) int {
	os := l.objSyms[i]
	if os.objidx == extObj {
		return l.payloads[os.s].ver
	}
	r := l.objs[os.objidx]
	return abiToVer(r.Sym(os.s).ABI(), r.version)
}

func (l *Loader) IsContentHashed(i Sym) bool {
	if l.IsExternal(i) {
		return l.contentHashed[i]
	}
	r, li := l.toLocal(i)
	return r.IsContentHashed(li)
}

func (l *Loader) IsFileLocal(i Sym) bool {
	return l.SymVersion(i) >= sym.SymVerStatic
}

// IsFromAssembly returns true if this symbol is derived from an
// object file generated by the Go assembler.
func (l *Loader) IsFromAssembly(i Sym) bool {
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		if pp.objidx != 0 {
			r := l.objs[pp.objidx]
			return r.FromAssembly()
		}
		return false
	}
	r, _ := l.toLocal(i)
	return r.FromAssembly()
}

// Returns the type of the i-th symbol.
func (l *Loader) SymType(i Sym) sym.SymKind {
	os := l.objSyms[i]
	if os.objidx == extObj {
		if pp := l.payloads[os.s]; pp != nil {
			return pp.kind
		}
		return 0
	}
	r := l.objs[os.objidx]
	return sym.AbiSymKindToSymKind[objabi.SymKind(r.Sym(os.s).Type())]
}

// Returns the attributes of the i-th symbol.
func (l *Loader) SymAttr(i Sym) uint8 {
	os := l.objSyms[i]
	if os.objidx == extObj {
		// TODO: do something? External symbols have different representation of attributes.
		// For now, ReflectMethod, NoSplit, GoType, and Typelink are used and they cannot be
		// set by external symbol.
		return 0
	}
	r := l.objs[os.objidx]
	return r.Sym(os.s).Flag()
}

// Returns the size of the i-th symbol.
func (l *Loader) SymSize(i Sym) int64 {
	os := l.objSyms[i]
	if os.objidx == extObj {
		return l.payloads[os.s].size
	}
	r := l.objs[os.objidx]
	return int64(r.Sym(os.s).Siz())
}

// AttrReachable returns true for symbols that are transitively
// referenced from the entry points. Unreachable symbols are not
// written to the output.
func (l *Loader) AttrReachable(i Sym) bool {
	return l.attrReachable[i>>5]&(1<<(i&31)) != 0
}

// AttrReachableAtomic is a concurrency-safe variant of AttrReachable.
func (l *Loader) AttrReachableAtomic(i Sym) bool {
	return atomic.LoadUint32(&l.attrReachable[i>>5])&(1<<(i&31)) != 0
}

// TryMarkReachable atomically marks symbol i reachable and reports whether it
// transitioned from unreachable to reachable.
func (l *Loader) TryMarkReachable(i Sym) bool {
	word := &l.attrReachable[i>>5]
	mask := uint32(1) << (i & 31)
	if atomic.LoadUint32(word)&mask != 0 {
		return false
	}
	return atomic.OrUint32(word, mask)&mask == 0
}

// AttrUsedInIfaceAtomic is a concurrency-safe variant of AttrUsedInIface.
func (l *Loader) AttrUsedInIfaceAtomic(i Sym) bool {
	return atomic.LoadUint32(&l.attrUsedInIface[i>>5])&(1<<(i&31)) != 0
}

// TryMarkUsedInIface atomically marks symbol i as UsedInIface and reports
// whether it transitioned from unset to set.
func (l *Loader) TryMarkUsedInIface(i Sym) bool {
	word := &l.attrUsedInIface[i>>5]
	mask := uint32(1) << (i & 31)
	if atomic.LoadUint32(word)&mask != 0 {
		return false
	}
	return atomic.OrUint32(word, mask)&mask == 0
}

// TryMarkLocal atomically marks symbol i as local.
func (l *Loader) TryMarkLocal(i Sym) {
	word := &l.attrLocal[i>>5]
	mask := uint32(1) << (i & 31)
	if atomic.LoadUint32(word)&mask != 0 {
		return
	}
	atomic.OrUint32(word, mask)
}

// SetAttrReachable sets the reachability property for a symbol (see
// AttrReachable).
func (l *Loader) SetAttrReachable(i Sym, v bool) {
	if v {
		l.attrReachable.Set(i)
	} else {
		l.attrReachable.Unset(i)
	}
}

// AttrOnList returns true for symbols that are on some list (such as
// the list of all text symbols, or one of the lists of data symbols)
// and is consulted to avoid bugs where a symbol is put on a list
// twice.
func (l *Loader) AttrOnList(i Sym) bool {
	return l.attrOnList.Has(i)
}

// SetAttrOnList sets the "on list" property for a symbol (see
// AttrOnList).
func (l *Loader) SetAttrOnList(i Sym, v bool) {
	if v {
		l.attrOnList.Set(i)
	} else {
		l.attrOnList.Unset(i)
	}
}

// AttrLocal returns true for symbols that are only visible within the
// module (executable or shared library) being linked. This attribute
// is applied to thunks and certain other linker-generated symbols.
func (l *Loader) AttrLocal(i Sym) bool {
	return l.attrLocal.Has(i)
}

// SetAttrLocal the "local" property for a symbol (see AttrLocal above).
func (l *Loader) SetAttrLocal(i Sym, v bool) {
	if v {
		l.attrLocal.Set(i)
	} else {
		l.attrLocal.Unset(i)
	}
}

// AttrUsedInIface returns true for a type symbol that is used in
// an interface.
func (l *Loader) AttrUsedInIface(i Sym) bool {
	return l.attrUsedInIface.Has(i)
}

func (l *Loader) SetAttrUsedInIface(i Sym, v bool) {
	if v {
		l.attrUsedInIface.Set(i)
	} else {
		l.attrUsedInIface.Unset(i)
	}
}

// SymAddr checks that a symbol is reachable, and returns its value.
func (l *Loader) SymAddr(i Sym) int64 {
	if !l.AttrReachable(i) {
		panic("unreachable symbol in symaddr")
	}
	return l.values[i]
}

// AttrNotInSymbolTable returns true for symbols that should not be
// added to the symbol table of the final generated load module.
func (l *Loader) AttrNotInSymbolTable(i Sym) bool {
	return l.attrNotInSymbolTable.Has(i)
}

// SetAttrNotInSymbolTable the "not in symtab" property for a symbol
// (see AttrNotInSymbolTable above).
func (l *Loader) SetAttrNotInSymbolTable(i Sym, v bool) {
	if v {
		l.attrNotInSymbolTable.Set(i)
	} else {
		l.attrNotInSymbolTable.Unset(i)
	}
}

// AttrVisibilityHidden symbols returns true for ELF symbols with
// visibility set to STV_HIDDEN. They become local symbols in
// the final executable. Only relevant when internally linking
// on an ELF platform.
func (l *Loader) AttrVisibilityHidden(i Sym) bool {
	if !l.IsExternal(i) {
		return false
	}
	return l.attrVisibilityHidden.Has(l.extIndex(i))
}

// SetAttrVisibilityHidden sets the "hidden visibility" property for a
// symbol (see AttrVisibilityHidden).
func (l *Loader) SetAttrVisibilityHidden(i Sym, v bool) {
	if !l.IsExternal(i) {
		panic("tried to set visibility attr on non-external symbol")
	}
	if v {
		l.attrVisibilityHidden.Set(l.extIndex(i))
	} else {
		l.attrVisibilityHidden.Unset(l.extIndex(i))
	}
}

// AttrDuplicateOK returns true for a symbol that can be present in
// multiple object files.
func (l *Loader) AttrDuplicateOK(i Sym) bool {
	if !l.IsExternal(i) {
		// TODO: if this path winds up being taken frequently, it
		// might make more sense to copy the flag value out of the object
		// into a larger bitmap during preload.
		r, li := l.toLocal(i)
		return r.Sym(li).Dupok()
	}
	return l.attrDuplicateOK.Has(l.extIndex(i))
}

// SetAttrDuplicateOK sets the "duplicate OK" property for an external
// symbol (see AttrDuplicateOK).
func (l *Loader) SetAttrDuplicateOK(i Sym, v bool) {
	if !l.IsExternal(i) {
		panic("tried to set dupok attr on non-external symbol")
	}
	if v {
		l.attrDuplicateOK.Set(l.extIndex(i))
	} else {
		l.attrDuplicateOK.Unset(l.extIndex(i))
	}
}

// AttrShared returns true for symbols compiled with the -shared option.
func (l *Loader) AttrShared(i Sym) bool {
	if !l.IsExternal(i) {
		// TODO: if this path winds up being taken frequently, it
		// might make more sense to copy the flag value out of the
		// object into a larger bitmap during preload.
		r, _ := l.toLocal(i)
		return r.Shared()
	}
	return l.attrShared.Has(l.extIndex(i))
}

// SetAttrShared sets the "shared" property for an external
// symbol (see AttrShared).
func (l *Loader) SetAttrShared(i Sym, v bool) {
	if !l.IsExternal(i) {
		panic(fmt.Sprintf("tried to set shared attr on non-external symbol %d %s", i, l.SymName(i)))
	}
	if v {
		l.attrShared.Set(l.extIndex(i))
	} else {
		l.attrShared.Unset(l.extIndex(i))
	}
}

// AttrExternal returns true for function symbols loaded from host
// object files.
func (l *Loader) AttrExternal(i Sym) bool {
	if !l.IsExternal(i) {
		return false
	}
	return l.attrExternal.Has(l.extIndex(i))
}

// SetAttrExternal sets the "external" property for a host object
// symbol (see AttrExternal).
func (l *Loader) SetAttrExternal(i Sym, v bool) {
	if !l.IsExternal(i) {
		panic(fmt.Sprintf("tried to set external attr on non-external symbol %q", l.SymName(i)))
	}
	if v {
		l.attrExternal.Set(l.extIndex(i))
	} else {
		l.attrExternal.Unset(l.extIndex(i))
	}
}

// AttrSpecial returns true for a symbols that do not have their
// address (i.e. Value) computed by the usual mechanism of
// data.go:dodata() & data.go:address().
func (l *Loader) AttrSpecial(i Sym) bool {
	return l.attrSpecial.Has(i)
}

// SetAttrSpecial sets the "special" property for a symbol (see
// AttrSpecial).
func (l *Loader) SetAttrSpecial(i Sym, v bool) {
	if v {
		l.attrSpecial.Set(i)
	} else {
		l.attrSpecial.Unset(i)
	}
}

// AttrCgoExportDynamic returns true for a symbol that has been
// specially marked via the "cgo_export_dynamic" compiler directive
// written by cgo (in response to //export directives in the source).
func (l *Loader) AttrCgoExportDynamic(i Sym) bool {
	_, ok := l.attrCgoExportDynamic[i]
	return ok
}

// SetAttrCgoExportDynamic sets the "cgo_export_dynamic" for a symbol
// (see AttrCgoExportDynamic).
func (l *Loader) SetAttrCgoExportDynamic(i Sym, v bool) {
	if v {
		l.attrCgoExportDynamic[i] = struct{}{}
	} else {
		delete(l.attrCgoExportDynamic, i)
	}
}

// ForAllCgoExportDynamic calls f for every symbol that has been
// marked with the "cgo_export_dynamic" compiler directive.
func (l *Loader) ForAllCgoExportDynamic(f func(Sym)) {
	for s := range l.attrCgoExportDynamic {
		f(s)
	}
}

// AttrCgoExportStatic returns true for a symbol that has been
// specially marked via the "cgo_export_static" directive
// written by cgo.
func (l *Loader) AttrCgoExportStatic(i Sym) bool {
	_, ok := l.attrCgoExportStatic[i]
	return ok
}

// SetAttrCgoExportStatic sets the "cgo_export_static" for a symbol
// (see AttrCgoExportStatic).
func (l *Loader) SetAttrCgoExportStatic(i Sym, v bool) {
	if v {
		l.attrCgoExportStatic[i] = struct{}{}
	} else {
		delete(l.attrCgoExportStatic, i)
	}
}

// ForAllCgoExportStatic returns an iterator over all symbols
// marked with the "cgo_export_static" compiler directive.
func (l *Loader) ForAllCgoExportStatic() iter.Seq[Sym] {
	return func(yield func(Sym) bool) {
		for s := range l.attrCgoExportStatic {
			if !yield(s) {
				break
			}
		}
	}
}

// IsGeneratedSym returns true if a symbol's been previously marked as a
// generator symbol through the SetIsGeneratedSym. The functions for generator
// symbols are kept in the Link context.
func (l *Loader) IsGeneratedSym(i Sym) bool {
	if !l.IsExternal(i) {
		return false
	}
	return l.generatedSyms.Has(l.extIndex(i))
}

// SetIsGeneratedSym marks symbols as generated symbols. Data shouldn't be
// stored in generated symbols, and a function is registered and called for
// each of these symbols.
func (l *Loader) SetIsGeneratedSym(i Sym, v bool) {
	if !l.IsExternal(i) {
		panic("only external symbols can be generated")
	}
	if v {
		l.generatedSyms.Set(l.extIndex(i))
	} else {
		l.generatedSyms.Unset(l.extIndex(i))
	}
}

func (l *Loader) AttrCgoExport(i Sym) bool {
	return l.AttrCgoExportDynamic(i) || l.AttrCgoExportStatic(i)
}

// AttrReadOnly returns true for a symbol whose underlying data
// is stored via a read-only mmap.
func (l *Loader) AttrReadOnly(i Sym) bool {
	if v, ok := l.attrReadOnly[i]; ok {
		return v
	}
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		if pp.objidx != 0 {
			return l.objs[pp.objidx].ReadOnly()
		}
		return false
	}
	r, _ := l.toLocal(i)
	return r.ReadOnly()
}

// SetAttrReadOnly sets the "data is read only" property for a symbol
// (see AttrReadOnly).
func (l *Loader) SetAttrReadOnly(i Sym, v bool) {
	l.attrReadOnly[i] = v
}

// AttrSubSymbol returns true for symbols that are listed as a
// sub-symbol of some other outer symbol. The sub/outer mechanism is
// used when loading host objects (sections from the host object
// become regular linker symbols and symbols go on the Sub list of
// their section) and for constructing the global offset table when
// internally linking a dynamic executable.
//
// Note that in later stages of the linker, we set Outer(S) to some
// container symbol C, but don't set Sub(C). Thus we have two
// distinct scenarios:
//
// - Outer symbol covers the address ranges of its sub-symbols.
//   Outer.Sub is set in this case.
// - Outer symbol doesn't cover the address ranges. It is zero-sized
//   and doesn't have sub-symbols. In the case, the inner symbol is
//   not actually a "SubSymbol". (Tricky!)
//
// This method returns TRUE only for sub-symbols in the first scenario.
//
// FIXME: would be better to do away with this and have a better way
// to represent container symbols.

func (l *Loader) AttrSubSymbol(i Sym) bool {
	// we don't explicitly store this attribute any more -- return
	// a value based on the sub-symbol setting.
	o := l.OuterSym(i)
	if o == 0 {
		return false
	}
	return l.SubSym(o) != 0
}

// Note that we don't have a 'SetAttrSubSymbol' method in the loader;
// clients should instead use the AddInteriorSym method to establish
// containment relationships for host object symbols.

// Returns whether the i-th symbol has ReflectMethod attribute set.
func (l *Loader) IsReflectMethod(i Sym) bool {
	return l.SymAttr(i)&goobj.SymFlagReflectMethod != 0
}

// Returns whether the i-th symbol is nosplit.
func (l *Loader) IsNoSplit(i Sym) bool {
	return l.SymAttr(i)&goobj.SymFlagNoSplit != 0
}

// Returns whether this is a Go type symbol.
func (l *Loader) IsGoType(i Sym) bool {
	return l.SymAttr(i)&goobj.SymFlagGoType != 0
}

// Returns whether this symbol should be included in typelink.
func (l *Loader) IsTypelink(i Sym) bool {
	return l.SymAttr(i)&goobj.SymFlagTypelink != 0
}

// Returns whether this symbol is an itab symbol.
func (l *Loader) IsItab(i Sym) bool {
	if l.IsExternal(i) {
		return false
	}
	r, li := l.toLocal(i)
	return r.Sym(li).IsItab()
}

// Returns whether this symbol is a dictionary symbol.
func (l *Loader) IsDict(i Sym) bool {
	if l.IsExternal(i) {
		return false
	}
	r, li := l.toLocal(i)
	return r.Sym(li).IsDict()
}

// Returns whether this symbol is a compiler-generated package init func.
func (l *Loader) IsPkgInit(i Sym) bool {
	if l.IsExternal(i) {
		return false
	}
	r, li := l.toLocal(i)
	return r.Sym(li).IsPkgInit()
}

// Return whether this is a trampoline of a deferreturn call.
func (l *Loader) IsDeferReturnTramp(i Sym) bool {
	return l.deferReturnTramp[i]
}

// Set that i is a trampoline of a deferreturn call.
func (l *Loader) SetIsDeferReturnTramp(i Sym, v bool) {
	l.deferReturnTramp[i] = v
}

// growValues grows the slice used to store symbol values.
func (l *Loader) growValues(reqLen int) {
	curLen := len(l.values)
	if reqLen > curLen {
		if reqLen <= cap(l.values) {
			l.values = l.values[:reqLen]
			return
		}
		newCap := reqLen + max(reqLen/4, 1024)
		nv := make([]int64, reqLen, newCap)
		copy(nv, l.values)
		l.values = nv
	}
}

// SymValue returns the value of the i-th symbol. i is global index.
func (l *Loader) SymValue(i Sym) int64 {
	return l.values[i]
}

// SetSymValue sets the value of the i-th symbol. i is global index.
func (l *Loader) SetSymValue(i Sym, val int64) {
	l.values[i] = val
}

// AddToSymValue adds to the value of the i-th symbol. i is the global index.
func (l *Loader) AddToSymValue(i Sym, val int64) {
	l.values[i] += val
}

// Returns the symbol content of the i-th symbol. i is global index.
func (l *Loader) Data(i Sym) []byte {
	os := l.objSyms[i]
	if os.objidx == extObj {
		if pp := l.payloads[os.s]; pp != nil {
			return pp.data
		}
		return nil
	}
	r := l.objs[os.objidx]
	return r.Data(os.s)
}

// Returns the symbol content of the i-th symbol as a string. i is global index.
func (l *Loader) DataString(i Sym) string {
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		return string(pp.data)
	}
	r, li := l.toLocal(i)
	return r.DataString(li)
}

// FreeData clears the symbol data of an external symbol, allowing the memory
// to be freed earlier. No-op for non-external symbols.
// i is global index.
func (l *Loader) FreeData(i Sym) {
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		if pp != nil {
			pp.data = nil
		}
	}
}

// SymAlign returns the alignment for a symbol.
func (l *Loader) SymAlign(i Sym) int32 {
	if int(i) >= len(l.align) {
		// align is extended lazily -- it the sym in question is
		// outside the range of the existing slice, then we assume its
		// alignment has not yet been set.
		return 0
	}
	// TODO: would it make sense to return an arch-specific
	// alignment depending on section type? E.g. STEXT => 32,
	// SDATA => 1, etc?
	abits := l.align[i]
	if abits == 0 {
		return 0
	}
	return int32(1 << (abits - 1))
}

// SetSymAlign sets the alignment for a symbol.
func (l *Loader) SetSymAlign(i Sym, align int32) {
	// Reject nonsense alignments.
	if align < 0 || align&(align-1) != 0 {
		panic("bad alignment value")
	}
	if int(i) >= len(l.align) {
		l.align = append(l.align, make([]uint8, l.NSym()-len(l.align))...)
	}
	l.align[i] = uint8(bits.Len32(uint32(align)))
}

// SymSect returns the section of the i-th symbol. i is global index.
func (l *Loader) SymSect(i Sym) *sym.Section {
	if int(i) >= len(l.symSects) {
		// symSects is extended lazily -- it the sym in question is
		// outside the range of the existing slice, then we assume its
		// section has not yet been set.
		return nil
	}
	return l.sects[l.symSects[i]]
}

// SetSymSect sets the section of the i-th symbol. i is global index.
func (l *Loader) SetSymSect(i Sym, sect *sym.Section) {
	if int(i) >= len(l.symSects) {
		l.symSects = append(l.symSects, make([]uint16, l.NSym()-len(l.symSects))...)
	}
	l.symSects[i] = sect.Index
}

// NewSection creates a new (output) section.
func (l *Loader) NewSection() *sym.Section {
	sect := new(sym.Section)
	idx := len(l.sects)
	if idx != int(uint16(idx)) {
		panic("too many sections created")
	}
	sect.Index = uint16(idx)
	l.sects = append(l.sects, sect)
	return sect
}

// SymDynimplib returns the "dynimplib" attribute for the specified
// symbol, making up a portion of the info for a symbol specified
// on a "cgo_import_dynamic" compiler directive.
func (l *Loader) SymDynimplib(i Sym) string {
	return l.dynimplib[i]
}

// SetSymDynimplib sets the "dynimplib" attribute for a symbol.
func (l *Loader) SetSymDynimplib(i Sym, value string) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetDynimplib")
	}
	if value == "" {
		delete(l.dynimplib, i)
	} else {
		l.dynimplib[i] = value
	}
}

// SymDynimpvers returns the "dynimpvers" attribute for the specified
// symbol, making up a portion of the info for a symbol specified
// on a "cgo_import_dynamic" compiler directive.
func (l *Loader) SymDynimpvers(i Sym) string {
	return l.dynimpvers[i]
}

// SetSymDynimpvers sets the "dynimpvers" attribute for a symbol.
func (l *Loader) SetSymDynimpvers(i Sym, value string) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetDynimpvers")
	}
	if value == "" {
		delete(l.dynimpvers, i)
	} else {
		l.dynimpvers[i] = value
	}
}

// SymExtname returns the "extname" value for the specified
// symbol.
func (l *Loader) SymExtname(i Sym) string {
	if s, ok := l.extname[i]; ok {
		return s
	}
	return l.SymName(i)
}

// SetSymExtname sets the  "extname" attribute for a symbol.
func (l *Loader) SetSymExtname(i Sym, value string) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetExtname")
	}
	if value == "" {
		delete(l.extname, i)
	} else {
		l.extname[i] = value
	}
}

func (l *Loader) SymWeakBinding(i Sym) bool {
	return l.weakBinding[i]
}

func (l *Loader) SetSymWeakBinding(i Sym, v bool) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetSymWeakBinding")
	}
	l.weakBinding[i] = v
}

// SymElfType returns the previously recorded ELF type for a symbol
// (used only for symbols read from shared libraries by ldshlibsyms).
// It is not set for symbols defined by the packages being linked or
// by symbols read by ldelf (and so is left as elf.STT_NOTYPE).
func (l *Loader) SymElfType(i Sym) elf.SymType {
	if et, ok := l.elfType[i]; ok {
		return et
	}
	return elf.STT_NOTYPE
}

// SetSymElfType sets the elf type attribute for a symbol.
func (l *Loader) SetSymElfType(i Sym, et elf.SymType) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetSymElfType")
	}
	if et == elf.STT_NOTYPE {
		delete(l.elfType, i)
	} else {
		l.elfType[i] = et
	}
}

// SymElfSym returns the ELF symbol index for a given loader
// symbol, assigned during ELF symtab generation.
func (l *Loader) SymElfSym(i Sym) int32 {
	if int(i) >= len(l.elfSym) {
		return 0
	}
	return l.elfSym[i]
}

// SetSymElfSym sets the elf symbol index for a symbol.
func (l *Loader) SetSymElfSym(i Sym, es int32) {
	if i == 0 {
		panic("bad sym index")
	}
	if int(i) >= len(l.elfSym) {
		if es == 0 {
			return
		}
		need := max(l.NSym(), int(i)+1)
		if need <= cap(l.elfSym) {
			l.elfSym = l.elfSym[:need]
		} else {
			newCap := need + max(need/8, 256)
			ns := make([]int32, need, newCap)
			copy(ns, l.elfSym)
			l.elfSym = ns
		}
	}
	l.elfSym[i] = es
}

// SymLocalElfSym returns the "local" ELF symbol index for a given loader
// symbol, assigned during ELF symtab generation.
func (l *Loader) SymLocalElfSym(i Sym) int32 {
	return l.localElfSym[i]
}

// SetSymLocalElfSym sets the "local" elf symbol index for a symbol.
func (l *Loader) SetSymLocalElfSym(i Sym, es int32) {
	if i == 0 {
		panic("bad sym index")
	}
	if es == 0 {
		delete(l.localElfSym, i)
	} else {
		l.localElfSym[i] = es
	}
}

// SymPlt returns the PLT offset of symbol s.
func (l *Loader) SymPlt(s Sym) int32 {
	if v, ok := l.plt[s]; ok {
		return v
	}
	return -1
}

// SetPlt sets the PLT offset of symbol i.
func (l *Loader) SetPlt(i Sym, v int32) {
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol for SetPlt")
	}
	if v == -1 {
		delete(l.plt, i)
	} else {
		l.plt[i] = v
	}
}

// SymGot returns the GOT offset of symbol s.
func (l *Loader) SymGot(s Sym) int32 {
	if v, ok := l.got[s]; ok {
		return v
	}
	return -1
}

// SetGot sets the GOT offset of symbol i.
func (l *Loader) SetGot(i Sym, v int32) {
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol for SetGot")
	}
	if v == -1 {
		delete(l.got, i)
	} else {
		l.got[i] = v
	}
}

// SymDynid returns the "dynid" property for the specified symbol.
func (l *Loader) SymDynid(i Sym) int32 {
	if s, ok := l.dynid[i]; ok {
		return s
	}
	return -1
}

// SetSymDynid sets the "dynid" property for a symbol.
func (l *Loader) SetSymDynid(i Sym, val int32) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetSymDynid")
	}
	if val == -1 {
		delete(l.dynid, i)
	} else {
		l.dynid[i] = val
	}
}

// DynidSyms returns the set of symbols for which dynID is set to an
// interesting (non-default) value. This is expected to be a fairly
// small set.
func (l *Loader) DynidSyms() []Sym {
	sl := make([]Sym, 0, len(l.dynid))
	for s := range l.dynid {
		sl = append(sl, s)
	}
	sort.Slice(sl, func(i, j int) bool { return sl[i] < sl[j] })
	return sl
}

// SymGoType returns the 'Gotype' property for a given symbol (set by
// the Go compiler for variable symbols). This version relies on
// reading aux symbols for the target sym -- it could be that a faster
// approach would be to check for gotype during preload and copy the
// results in to a map (might want to try this at some point and see
// if it helps speed things up).
func (l *Loader) SymGoType(i Sym) Sym { return l.aux1(i, goobj.AuxGotype) }

// SymUnit returns the compilation unit for a given symbol (which will
// typically be nil for external or linker-manufactured symbols).
func (l *Loader) SymUnit(i Sym) *sym.CompilationUnit {
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		if pp.objidx != 0 {
			r := l.objs[pp.objidx]
			return r.unit
		}
		return nil
	}
	r, _ := l.toLocal(i)
	return r.unit
}

// SymPkg returns the package where the symbol came from (for
// regular compiler-generated Go symbols), but in the case of
// building with "-linkshared" (when a symbol is read from a
// shared library), will hold the library name.
// NOTE: this corresponds to sym.Symbol.File field.
func (l *Loader) SymPkg(i Sym) string {
	if f, ok := l.symPkg[i]; ok {
		return f
	}
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		if pp.objidx != 0 {
			r := l.objs[pp.objidx]
			return r.unit.Lib.Pkg
		}
		return ""
	}
	r, _ := l.toLocal(i)
	return r.unit.Lib.Pkg
}

// SetSymPkg sets the package/library for a symbol. This is
// needed mainly for external symbols, specifically those imported
// from shared libraries.
func (l *Loader) SetSymPkg(i Sym, pkg string) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetSymPkg")
	}
	l.symPkg[i] = pkg
}

// SymLocalentry returns an offset in bytes of the "local entry" of a symbol.
//
// On PPC64, a value of 1 indicates the symbol does not use or preserve a TOC
// pointer in R2, nor does it have a distinct local entry.
func (l *Loader) SymLocalentry(i Sym) uint8 {
	return l.localentry[i]
}

// SetSymLocalentry sets the "local entry" offset attribute for a symbol.
func (l *Loader) SetSymLocalentry(i Sym, value uint8) {
	// reject bad symbols
	if i >= Sym(len(l.objSyms)) || i == 0 {
		panic("bad symbol index in SetSymLocalentry")
	}
	if value == 0 {
		delete(l.localentry, i)
	} else {
		l.localentry[i] = value
	}
}

// Returns the number of aux symbols given a global index.
func (l *Loader) NAux(i Sym) int {
	if l.IsExternal(i) {
		return 0
	}
	r, li := l.toLocal(i)
	return r.NAux(li)
}

// Returns the "handle" to the j-th aux symbol of the i-th symbol.
func (l *Loader) Aux(i Sym, j int) Aux {
	if l.IsExternal(i) {
		return Aux{}
	}
	r, li := l.toLocal(i)
	if j >= r.NAux(li) {
		return Aux{}
	}
	return Aux{r.Aux(li, j), r, l}
}

// WasmImportSym returns the auxiliary WebAssembly import symbol associated with
// a given function symbol. The aux sym only exists for Go function stubs that
// have been annotated with the //go:wasmimport directive.  The aux sym
// contains the information necessary for the linker to add a WebAssembly
// import statement.
// (https://webassembly.github.io/spec/core/syntax/modules.html#imports)
func (l *Loader) WasmImportSym(fnSymIdx Sym) Sym {
	if !l.SymType(fnSymIdx).IsText() {
		log.Fatalf("error: non-function sym %d/%s t=%s passed to WasmImportSym", fnSymIdx, l.SymName(fnSymIdx), l.SymType(fnSymIdx).String())
	}
	return l.aux1(fnSymIdx, goobj.AuxWasmImport)
}

func (l *Loader) WasmTypeSym(s Sym) Sym {
	return l.aux1(s, goobj.AuxWasmType)
}

// SEHUnwindSym returns the auxiliary SEH unwind symbol associated with
// a given function symbol.
func (l *Loader) SEHUnwindSym(fnSymIdx Sym) Sym {
	if !l.SymType(fnSymIdx).IsText() {
		log.Fatalf("error: non-function sym %d/%s t=%s passed to SEHUnwindSym", fnSymIdx, l.SymName(fnSymIdx), l.SymType(fnSymIdx).String())
	}

	return l.aux1(fnSymIdx, goobj.AuxSehUnwindInfo)
}

// GetFuncDwarfAuxSyms collects and returns the auxiliary DWARF
// symbols associated with a given function symbol.  Prior to the
// introduction of the loader, this was done purely using name
// lookups, e.f. for function with name XYZ we would then look up
// go.info.XYZ, etc.
func (l *Loader) GetFuncDwarfAuxSyms(fnSymIdx Sym) (auxDwarfInfo, auxDwarfLoc, auxDwarfRanges, auxDwarfLines Sym) {
	if !l.SymType(fnSymIdx).IsText() {
		log.Fatalf("error: non-function sym %d/%s t=%s passed to GetFuncDwarfAuxSyms", fnSymIdx, l.SymName(fnSymIdx), l.SymType(fnSymIdx).String())
	}
	r, auxs := l.auxs(fnSymIdx)

	for i := range auxs {
		a := &auxs[i]
		switch a.Type() {
		case goobj.AuxDwarfInfo:
			auxDwarfInfo = l.resolve(r, a.Sym())
			if l.SymType(auxDwarfInfo) != sym.SDWARFFCN {
				panic("aux dwarf info sym with wrong type")
			}
		case goobj.AuxDwarfLoc:
			auxDwarfLoc = l.resolve(r, a.Sym())
			if l.SymType(auxDwarfLoc) != sym.SDWARFLOC {
				panic("aux dwarf loc sym with wrong type")
			}
		case goobj.AuxDwarfRanges:
			auxDwarfRanges = l.resolve(r, a.Sym())
			if l.SymType(auxDwarfRanges) != sym.SDWARFRANGE {
				panic("aux dwarf ranges sym with wrong type")
			}
		case goobj.AuxDwarfLines:
			auxDwarfLines = l.resolve(r, a.Sym())
			if l.SymType(auxDwarfLines) != sym.SDWARFLINES {
				panic("aux dwarf lines sym with wrong type")
			}
		}
	}
	return
}

func (l *Loader) GetVarDwarfAuxSym(i Sym) Sym {
	aux := l.aux1(i, goobj.AuxDwarfInfo)
	if aux != 0 && l.SymType(aux) != sym.SDWARFVAR {
		fmt.Println(l.SymName(i), l.SymType(i), l.SymType(aux), sym.SDWARFVAR)
		panic("aux dwarf info sym with wrong type")
	}
	return aux
}

// AddInteriorSym sets up 'interior' as an interior symbol of
// container/payload symbol 'container'. An interior symbol does not
// itself have data, but gives a name to a subrange of the data in its
// container symbol. The container itself may or may not have a name.
// This method is intended primarily for use in the host object
// loaders, to capture the semantics of symbols and sections in an
// object file. When reading a host object file, we'll typically
// encounter a static section symbol (ex: ".text") containing content
// for a collection of functions, then a series of ELF (or macho, etc)
// symbol table entries each of which points into a sub-section
// (offset and length) of its corresponding container symbol. Within
// the go linker we create a loader.Sym for the container (which is
// expected to have the actual content/payload) and then a set of
// interior loader.Sym's that point into a portion of the container.
func (l *Loader) AddInteriorSym(container Sym, interior Sym) {
	// The interior symbols for a container are not expected to have
	// content/data or relocations.
	if len(l.Data(interior)) != 0 {
		panic("unexpected non-empty interior symbol")
	}
	// Interior symbol is expected to be in the symbol table.
	if l.AttrNotInSymbolTable(interior) {
		panic("interior symbol must be in symtab")
	}
	// Only a single level of containment is allowed.
	if l.OuterSym(container) != 0 {
		panic("outer has outer itself")
	}
	// Interior sym should not already have a sibling.
	if l.SubSym(interior) != 0 {
		panic("sub set for subsym")
	}
	// Interior sym should not already point at a container.
	if l.OuterSym(interior) != 0 {
		panic("outer already set for subsym")
	}
	l.sub[interior] = l.sub[container]
	l.sub[container] = interior
	l.outer[interior] = container
}

// OuterSym gets the outer/container symbol.
func (l *Loader) OuterSym(i Sym) Sym {
	return l.outer[i]
}

// SubSym gets the subsymbol for host object loaded symbols.
func (l *Loader) SubSym(i Sym) Sym {
	return l.sub[i]
}

// growOuter grows the slice used to store outer symbol.
func (l *Loader) growOuter(reqLen int) {
	curLen := len(l.outer)
	if reqLen > curLen {
		if reqLen <= cap(l.outer) {
			l.outer = l.outer[:reqLen]
			return
		}
		newCap := reqLen + max(reqLen/4, 1024)
		no := make([]Sym, reqLen, newCap)
		copy(no, l.outer)
		l.outer = no
	}
}

// SetCarrierSym declares that 'c' is the carrier or container symbol
// for 's'. Carrier symbols are used in the linker to as a container
// for a collection of sub-symbols where the content of the
// sub-symbols is effectively concatenated to form the content of the
// carrier. The carrier is given a name in the output symbol table
// while the sub-symbol names are not. For example, the Go compiler
// emits named string symbols (type SGOSTRING) when compiling a
// package; after being deduplicated, these symbols are collected into
// a single unit by assigning them a new carrier symbol named
// "go:string.*" (which appears in the final symbol table for the
// output load module).
func (l *Loader) SetCarrierSym(s Sym, c Sym) {
	if c == 0 {
		panic("invalid carrier in SetCarrierSym")
	}
	if s == 0 {
		panic("invalid sub-symbol in SetCarrierSym")
	}
	// Carrier symbols are not expected to have content/data. It is
	// ok for them to have non-zero size (to allow for use of generator
	// symbols).
	if len(l.Data(c)) != 0 {
		panic("unexpected non-empty carrier symbol")
	}
	l.outer[s] = c
	// relocsym's foldSubSymbolOffset requires that we only
	// have a single level of containment-- enforce here.
	if l.outer[c] != 0 {
		panic("invalid nested carrier sym")
	}
}

// Initialize Reachable bitmap and its siblings for running deadcode pass.
func (l *Loader) InitReachable() {
	l.growAttrBitmaps(l.NSym() + 1)
}

type symWithVal struct {
	s Sym
	v int64
}
type bySymValue []symWithVal

func (s bySymValue) Len() int           { return len(s) }
func (s bySymValue) Swap(i, j int)      { s[i], s[j] = s[j], s[i] }
func (s bySymValue) Less(i, j int) bool { return s[i].v < s[j].v }

// SortSub walks through the sub-symbols for 's' and sorts them
// in place by increasing value. Return value is the new
// sub symbol for the specified outer symbol.
func (l *Loader) SortSub(s Sym) Sym {

	if s == 0 || l.sub[s] == 0 {
		return s
	}

	// Sort symbols using a slice first. Use a stable sort on the off
	// chance that there's more than once symbol with the same value,
	// so as to preserve reproducible builds.
	sl := []symWithVal{}
	for ss := l.sub[s]; ss != 0; ss = l.sub[ss] {
		sl = append(sl, symWithVal{s: ss, v: l.SymValue(ss)})
	}
	sort.Stable(bySymValue(sl))

	// Then apply any changes needed to the sub map.
	ns := Sym(0)
	for i := len(sl) - 1; i >= 0; i-- {
		s := sl[i].s
		l.sub[s] = ns
		ns = s
	}

	// Update sub for outer symbol, then return
	l.sub[s] = sl[0].s
	return sl[0].s
}

// SortSyms sorts a list of symbols by their value.
func (l *Loader) SortSyms(ss []Sym) {
	sort.SliceStable(ss, func(i, j int) bool { return l.SymValue(ss[i]) < l.SymValue(ss[j]) })
}

// Insure that reachable bitmap and its siblings have enough size.
func (l *Loader) growAttrBitmaps(reqLen int) {
	if reqLen > l.attrReachable.Len() {
		// These are indexed by global symbol
		l.attrReachable = growBitmap(reqLen, l.attrReachable)
		l.attrOnList = growBitmap(reqLen, l.attrOnList)
		l.attrLocal = growBitmap(reqLen, l.attrLocal)
		l.attrNotInSymbolTable = growBitmap(reqLen, l.attrNotInSymbolTable)
		l.attrUsedInIface = growBitmap(reqLen, l.attrUsedInIface)
		l.attrSpecial = growBitmap(reqLen, l.attrSpecial)
	}
	l.growExtAttrBitmaps()
}

func (l *Loader) growExtAttrBitmaps() {
	// These are indexed by external symbol index (e.g. l.extIndex(i))
	extReqLen := len(l.payloads)
	if extReqLen > l.attrVisibilityHidden.Len() {
		l.attrVisibilityHidden = growBitmap(extReqLen, l.attrVisibilityHidden)
		l.attrDuplicateOK = growBitmap(extReqLen, l.attrDuplicateOK)
		l.attrShared = growBitmap(extReqLen, l.attrShared)
		l.attrExternal = growBitmap(extReqLen, l.attrExternal)
		l.generatedSyms = growBitmap(extReqLen, l.generatedSyms)
	}
}

func (relocs *Relocs) Count() int { return len(relocs.rs) }

// At returns the j-th reloc for a global symbol.
func (relocs *Relocs) At(j int) Reloc {
	return Reloc{&relocs.rs[j], relocs.r, relocs.l}
}

//go:noinline
func panicInvalidSym(i Sym) {
	panic(fmt.Sprintf("trying to get oreader for invalid sym %d\n\n", i))
}

// Relocs returns a Relocs object for the given global sym.
func (l *Loader) Relocs(i Sym) Relocs {
	os := l.objSyms[i]
	if os.objidx == extObj {
		return Relocs{rs: l.payloads[os.s].relocs, li: os.s, r: l.extReader, l: l}
	}
	r := l.objs[os.objidx]
	if r == nil {
		panicInvalidSym(i)
	}
	return Relocs{rs: r.Relocs(os.s), li: os.s, r: r, l: l}
}

// SymtabClassify returns the symbol metadata needed by symtab's classification loop
// in a single objSyms/oReader/osym lookup instead of 5-6 separate Loader calls.
func (l *Loader) SymtabClassify(i Sym, isNotExternal, isInternal bool) (notInSymtab bool, st sym.SymKind, name string, isItab bool) {
	os := l.objSyms[i]
	if os.objidx == extObj {
		pp := l.payloads[os.s]
		var ver int
		if pp != nil {
			ver = pp.ver
			st = pp.kind
		}
		if (isNotExternal && ver >= sym.SymVerStatic && !l.IsFromAssembly(i) && l.SymPkg(i) != "") ||
			(isInternal && st == sym.SCOVERAGE_COUNTER) {
			notInSymtab = true
		}
		if !l.AttrReachable(i) || l.AttrSpecial(i) {
			return notInSymtab, 0, "", false
		}
		if st == sym.SNOPTRBSS || st == sym.SRODATA || st == sym.SGOFUNC {
			if pp != nil {
				name = pp.name
			}
		}
		return notInSymtab, st, name, false
	}
	r := l.objs[os.objidx]
	osym := r.Sym(os.s)
	st = sym.AbiSymKindToSymKind[objabi.SymKind(osym.Type())]
	if isNotExternal && abiToVer(osym.ABI(), r.version) >= sym.SymVerStatic && !r.FromAssembly() {
		var pkg string
		if len(l.symPkg) > 0 {
			if f, ok := l.symPkg[i]; ok {
				pkg = f
			} else {
				pkg = r.unit.Lib.Pkg
			}
		} else {
			pkg = r.unit.Lib.Pkg
		}
		if pkg != "" {
			notInSymtab = true
		}
	}
	if !notInSymtab && isInternal && st == sym.SCOVERAGE_COUNTER {
		notInSymtab = true
	}
	if !l.AttrReachable(i) || l.AttrSpecial(i) {
		return notInSymtab, 0, "", false
	}
	if st == sym.SNOPTRBSS || st == sym.SRODATA || st == sym.SGOFUNC {
		name = osym.Name(r.Reader)
		isItab = osym.IsItab()
	}
	return notInSymtab, st, name, isItab
}

// relocs returns a Relocs object given a local sym index and reader.
func (l *Loader) relocs(r *oReader, li uint32) Relocs {
	var rs []goobj.Reloc
	if l.isExtReader(r) {
		pp := l.payloads[li]
		rs = pp.relocs
	} else {
		rs = r.Relocs(li)
	}
	return Relocs{
		rs: rs,
		li: li,
		r:  r,
		l:  l,
	}
}

func (l *Loader) auxs(i Sym) (*oReader, []goobj.Aux) {
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		return l.objs[pp.objidx], pp.auxs
	} else {
		r, li := l.toLocal(i)
		return r, r.Auxs(li)
	}
}

// Returns a specific aux symbol of type t for symbol i.
func (l *Loader) aux1(i Sym, t uint8) Sym {
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		if a.Type() == t {
			return l.resolve(r, a.Sym())
		}
	}
	return 0
}

func (l *Loader) Pcsp(i Sym) Sym { return l.aux1(i, goobj.AuxPcsp) }

// Returns all aux symbols of per-PC data for symbol i.
// tmp is a scratch space for the pcdata slice.
func (l *Loader) PcdataAuxs(i Sym, tmp []Sym) (pcsp, pcfile, pcline, pcinline Sym, pcdata []Sym) {
	pcdata = tmp[:0]
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxPcsp:
			pcsp = l.resolve(r, a.Sym())
		case goobj.AuxPcline:
			pcline = l.resolve(r, a.Sym())
		case goobj.AuxPcfile:
			pcfile = l.resolve(r, a.Sym())
		case goobj.AuxPcinline:
			pcinline = l.resolve(r, a.Sym())
		case goobj.AuxPcdata:
			pcdata = append(pcdata, l.resolve(r, a.Sym()))
		}
	}
	return
}

// Returns the number of pcdata for symbol i.
func (l *Loader) NumPcdata(i Sym) int {
	n := 0
	_, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		if a.Type() == goobj.AuxPcdata {
			n++
		}
	}
	return n
}

// Returns all funcdata symbols of symbol i.
// tmp is a scratch space.
func (l *Loader) Funcdata(i Sym, tmp []Sym) []Sym {
	fd := tmp[:0]
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		if a.Type() == goobj.AuxFuncdata {
			fd = append(fd, l.resolve(r, a.Sym()))
		}
	}
	return fd
}

// Returns the number of funcdata for symbol i.
func (l *Loader) NumFuncdata(i Sym) int {
	n := 0
	_, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		if a.Type() == goobj.AuxFuncdata {
			n++
		}
	}
	return n
}

// FuncInfo provides hooks to access goobj.FuncInfo in the objects.
type FuncInfo struct {
	l       *Loader
	r       *oReader
	data    []byte
	lengths goobj.FuncInfoLengths
}

func (fi *FuncInfo) Valid() bool { return fi.r != nil }

func (fi *FuncInfo) Args() int {
	return int((*goobj.FuncInfo)(nil).ReadArgs(fi.data))
}

func (fi *FuncInfo) Locals() int {
	return int((*goobj.FuncInfo)(nil).ReadLocals(fi.data))
}

func (fi *FuncInfo) FuncID() abi.FuncID {
	return (*goobj.FuncInfo)(nil).ReadFuncID(fi.data)
}

func (fi *FuncInfo) FuncFlag() abi.FuncFlag {
	return (*goobj.FuncInfo)(nil).ReadFuncFlag(fi.data)
}

func (fi *FuncInfo) StartLine() int32 {
	return (*goobj.FuncInfo)(nil).ReadStartLine(fi.data)
}

// Preload has to be called prior to invoking the various methods
// below related to pcdata, funcdataoff, files, and inltree nodes.
func (fi *FuncInfo) Preload() {
	fi.lengths = (*goobj.FuncInfo)(nil).ReadFuncInfoLengths(fi.data)
}

func (fi *FuncInfo) NumFile() uint32 {
	if !fi.lengths.Initialized {
		panic("need to call Preload first")
	}
	return fi.lengths.NumFile
}

func (fi *FuncInfo) File(k int) goobj.CUFileIndex {
	if !fi.lengths.Initialized {
		panic("need to call Preload first")
	}
	return (*goobj.FuncInfo)(nil).ReadFile(fi.data, fi.lengths.FileOff, uint32(k))
}

// TopFrame returns true if the function associated with this FuncInfo
// is an entry point, meaning that unwinders should stop when they hit
// this function.
func (fi *FuncInfo) TopFrame() bool {
	return (fi.FuncFlag() & abi.FuncFlagTopFrame) != 0
}

type InlTreeNode struct {
	Parent   int32
	File     goobj.CUFileIndex
	Line     int32
	Func     Sym
	ParentPC int32
}

func (fi *FuncInfo) NumInlTree() uint32 {
	if !fi.lengths.Initialized {
		panic("need to call Preload first")
	}
	return fi.lengths.NumInlTree
}

func (fi *FuncInfo) InlTree(k int) InlTreeNode {
	if !fi.lengths.Initialized {
		panic("need to call Preload first")
	}
	node := (*goobj.FuncInfo)(nil).ReadInlTree(fi.data, fi.lengths.InlTreeOff, uint32(k))
	return InlTreeNode{
		Parent:   node.Parent,
		File:     node.File,
		Line:     node.Line,
		Func:     fi.l.resolve(fi.r, node.Func),
		ParentPC: node.ParentPC,
	}
}

func (l *Loader) FuncInfo(i Sym) FuncInfo {
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		if a.Type() == goobj.AuxFuncInfo {
			b := r.Data(a.Sym().SymIdx)
			return FuncInfo{l, r, b, goobj.FuncInfoLengths{}}
		}
	}
	return FuncInfo{}
}

// FuncInfoAndPcsp returns both FuncInfo and Pcsp aux symbol in a single aux scan.
func (l *Loader) FuncInfoAndPcsp(i Sym) (FuncInfo, Sym) {
	r, auxs := l.auxs(i)
	var fi FuncInfo
	var pcsp Sym
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxFuncInfo:
			b := r.Data(a.Sym().SymIdx)
			fi = FuncInfo{l, r, b, goobj.FuncInfoLengths{}}
		case goobj.AuxPcsp:
			pcsp = l.resolve(r, a.Sym())
		}
	}
	return fi, pcsp
}

// FuncAuxCounts returns FuncInfo, number of AuxPcdata, and number of AuxFuncdata in a single aux scan.
func (l *Loader) FuncAuxCounts(i Sym) (fi FuncInfo, numPcdata, numFuncdata int) {
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxFuncInfo:
			b := r.Data(a.Sym().SymIdx)
			fi = FuncInfo{l, r, b, goobj.FuncInfoLengths{}}
		case goobj.AuxPcdata:
			numPcdata++
		case goobj.AuxFuncdata:
			numFuncdata++
		}
	}
	return fi, numPcdata, numFuncdata
}

// FuncInfoAndPcdataAuxs returns FuncInfo and all per-PC aux syms in a single aux scan.
func (l *Loader) FuncInfoAndPcdataAuxs(i Sym, tmp []Sym) (fi FuncInfo, pcsp, pcfile, pcline, pcinline Sym, pcdata []Sym) {
	pcdata = tmp[:0]
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxFuncInfo:
			b := r.Data(a.Sym().SymIdx)
			fi = FuncInfo{l, r, b, goobj.FuncInfoLengths{}}
		case goobj.AuxPcsp:
			pcsp = l.resolve(r, a.Sym())
		case goobj.AuxPcline:
			pcline = l.resolve(r, a.Sym())
		case goobj.AuxPcfile:
			pcfile = l.resolve(r, a.Sym())
		case goobj.AuxPcinline:
			pcinline = l.resolve(r, a.Sym())
		case goobj.AuxPcdata:
			pcdata = append(pcdata, l.resolve(r, a.Sym()))
		}
	}
	return
}

// FuncInfoAndFuncdata returns FuncInfo and all AuxFuncdata syms in a single aux scan.
func (l *Loader) FuncInfoAndFuncdata(i Sym, tmp []Sym) (fi FuncInfo, fd []Sym) {
	fd = tmp[:0]
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxFuncInfo:
			b := r.Data(a.Sym().SymIdx)
			fi = FuncInfo{l, r, b, goobj.FuncInfoLengths{}}
		case goobj.AuxFuncdata:
			fd = append(fd, l.resolve(r, a.Sym()))
		}
	}
	return fi, fd
}

// FuncAllAuxs returns FuncInfo, per-PC aux syms, and funcdata syms in a single aux scan.
func (l *Loader) FuncAllAuxs(i Sym, tmpPc, tmpFd []Sym) (fi FuncInfo, pcsp, pcfile, pcline, pcinline Sym, pcdata, fd []Sym) {
	pcdata = tmpPc[:0]
	fd = tmpFd[:0]
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxFuncInfo:
			b := r.Data(a.Sym().SymIdx)
			fi = FuncInfo{l, r, b, goobj.FuncInfoLengths{}}
		case goobj.AuxPcsp:
			ref := a.Sym()
			if pcsp = l.resolveFast(r, ref); pcsp == 0 {
				pcsp = l.resolveSlow(r, ref)
			}
		case goobj.AuxPcline:
			ref := a.Sym()
			if pcline = l.resolveFast(r, ref); pcline == 0 {
				pcline = l.resolveSlow(r, ref)
			}
		case goobj.AuxPcfile:
			ref := a.Sym()
			if pcfile = l.resolveFast(r, ref); pcfile == 0 {
				pcfile = l.resolveSlow(r, ref)
			}
		case goobj.AuxPcinline:
			ref := a.Sym()
			if pcinline = l.resolveFast(r, ref); pcinline == 0 {
				pcinline = l.resolveSlow(r, ref)
			}
		case goobj.AuxPcdata:
			ref := a.Sym()
			sym := l.resolveFast(r, ref)
			if sym == 0 {
				sym = l.resolveSlow(r, ref)
			}
			pcdata = append(pcdata, sym)
		case goobj.AuxFuncdata:
			ref := a.Sym()
			sym := l.resolveFast(r, ref)
			if sym == 0 {
				sym = l.resolveSlow(r, ref)
			}
			fd = append(fd, sym)
		}
	}
	return
}

// DeadcodeSymInfo returns symbol flag, flag2, isExternal, relocs, and non-AuxGotype aux syms
// in a single objSyms/oReader lookup for deadcode flood.
func (l *Loader) DeadcodeSymInfo(i Sym, auxTmp []Sym) (flag, flag2 uint8, isExt bool, relocs Relocs, auxSyms []Sym) {
	auxSyms = auxTmp[:0]
	os := l.objSyms[i]
	if os.objidx == extObj {
		pp := l.payloads[os.s]
		return 0, 0, true, Relocs{rs: pp.relocs, li: os.s, r: l.extReader, l: l}, auxSyms
	}
	r := l.objs[os.objidx]
	if r == nil {
		panicInvalidSym(i)
	}
	osym := r.Sym(os.s)
	auxs := r.Auxs(os.s)
	for j := range auxs {
		a := &auxs[j]
		if a.Type() != goobj.AuxGotype {
			ref := a.Sym()
			sym := l.resolveFast(r, ref)
			if sym == 0 {
				sym = l.resolveSlow(r, ref)
			}
			auxSyms = append(auxSyms, sym)
		}
	}
	return osym.Flag(), osym.Flag2(), false, Relocs{rs: r.Relocs(os.s), li: os.s, r: r, l: l}, auxSyms
}

// VarGoTypeAndDwarfAux returns both AuxGotype and AuxDwarfInfo (SDWARFVAR) in a single aux scan.
func (l *Loader) VarGoTypeAndDwarfAux(i Sym) (gotype Sym, varDIE Sym) {
	r, auxs := l.auxs(i)
	for j := range auxs {
		a := &auxs[j]
		switch a.Type() {
		case goobj.AuxGotype:
			if gotype == 0 {
				gotype = l.resolve(r, a.Sym())
			}
		case goobj.AuxDwarfInfo:
			if varDIE == 0 {
				varDIE = l.resolve(r, a.Sym())
			}
		}
	}
	if varDIE != 0 && l.SymType(varDIE) != sym.SDWARFVAR {
		fmt.Println(l.SymName(i), l.SymType(i), l.SymType(varDIE), sym.SDWARFVAR)
		panic("aux dwarf info sym with wrong type")
	}
	return gotype, varDIE
}

// Preload a package: adds autolib.
// Does not add defined package or non-packaged symbols to the symbol table.
// These are done in LoadSyms.
// Does not read symbol data.
// Returns the fingerprint of the object.
func (l *Loader) Preload(localSymVersion int, f *bio.Reader, lib *sym.Library, unit *sym.CompilationUnit, length int64) goobj.FingerprintType {
	roObject, readonly, err := f.Slice(uint64(length)) // TODO: no need to map blocks that are for tools only (e.g. RefName)
	if err != nil {
		log.Fatal("cannot read object file:", err)
	}
	r := goobj.NewReaderFromBytes(roObject, readonly)
	if r == nil {
		if len(roObject) >= 8 && bytes.Equal(roObject[:8], []byte("\x00go114ld")) {
			log.Fatalf("found object file %s in old format", f.File().Name())
		}
		panic("cannot read object file")
	}
	pkgprefix := objabi.PathToPrefix(lib.Pkg) + "."
	ndef := r.NSym()
	nhashed64def := r.NHashed64def()
	nhasheddef := r.NHasheddef()
	or := &oReader{
		Reader:       r,
		unit:         unit,
		version:      localSymVersion,
		pkgprefix:    pkgprefix,
		syms:         make([]Sym, ndef+nhashed64def+nhasheddef+r.NNonpkgdef()+r.NNonpkgref()),
		ndef:         ndef,
		nhasheddef:   nhasheddef,
		nhashed64def: nhashed64def,
		objidx:       uint32(len(l.objs)),
		selfOffs: [5]uint32{
			goobj.PkgIdxSelf - goobj.PkgIdxSelf:     0,
			goobj.PkgIdxHashed - goobj.PkgIdxSelf:   uint32(ndef + nhashed64def),
			goobj.PkgIdxHashed64 - goobj.PkgIdxSelf: uint32(ndef),
			goobj.PkgIdxNone - goobj.PkgIdxSelf:     uint32(ndef + nhashed64def + nhasheddef),
		},
	}

	if r.Unlinkable() {
		log.Fatalf("link: unlinkable object (from package %s) - compiler requires -p flag", lib.Pkg)
	}

	// Autolib
	lib.Autolib = append(lib.Autolib, r.Autolib()...)

	// DWARF file table
	nfile := r.NFile()
	unit.FileTable = make([]string, nfile)
	for i := range unit.FileTable {
		unit.FileTable[i] = r.File(i)
	}

	l.addObj(lib.Pkg, or)

	// The caller expects us consuming all the data
	f.MustSeek(length, io.SeekCurrent)

	return r.Fingerprint()
}

type hashed64Entry struct {
	key  uint64
	sym  Sym
	size uint32
}

type hashed64Table struct {
	entries []hashed64Entry
	mask    uint64
	count   int
}

func newHashed64Table(hint int) hashed64Table {
	size := 16
	for size < hint*2 {
		size <<= 1
	}
	return hashed64Table{
		entries: make([]hashed64Entry, size),
		mask:    uint64(size - 1),
	}
}

func (t *hashed64Table) grow() {
	newSize := len(t.entries) * 2
	if newSize < 16 {
		newSize = 16
	}
	newEntries := make([]hashed64Entry, newSize)
	mask := uint64(newSize - 1)
	for _, e := range t.entries {
		if e.sym == 0 {
			continue
		}
		h := e.key * 0x9e3779b97f4a7c15
		idx := (h ^ (h >> 32)) & mask
		for newEntries[idx].sym != 0 {
			idx = (idx + 1) & mask
		}
		newEntries[idx] = e
	}
	t.entries = newEntries
	t.mask = mask
}

type hashedEntry struct {
	sym  Sym
	size uint32
	key  goobj.HashType
}

type hashedTable struct {
	entries []hashedEntry
	mask    uint64
	count   int
}

func newHashedTable(hint int) hashedTable {
	size := 16
	for size < hint*2 {
		size <<= 1
	}
	return hashedTable{
		entries: make([]hashedEntry, size),
		mask:    uint64(size - 1),
	}
}

func (t *hashedTable) grow() {
	newSize := len(t.entries) * 2
	if newSize < 16 {
		newSize = 16
	}
	newEntries := make([]hashedEntry, newSize)
	mask := uint64(newSize - 1)
	for _, e := range t.entries {
		if e.sym == 0 {
			continue
		}
		idx := (binary.LittleEndian.Uint64(e.key[:8]) >> 3) & mask
		for newEntries[idx].sym != 0 {
			idx = (idx + 1) & mask
		}
		newEntries[idx] = e
	}
	t.entries = newEntries
	t.mask = mask
}

// Holds the loader along with temporary states for loading symbols.
type loadState struct {
	l            *Loader
	hashed64Syms hashed64Table // short hashed (content-addressable) symbols, keyed by content hash
	hashedSyms   hashedTable   // hashed (content-addressable) symbols, keyed by content hash

	linknameVarRefs []linknameVarRef // linknamed var refererces
}

type linknameVarRef struct {
	pkg  *oReader // package of reference (not definition)
	name string
	sym  Sym
}

func (st *loadState) addHashed64Sym(r *oReader, li uint32, siz uint32) Sym {
	l := st.l
	t := &st.hashed64Syms
	if len(t.entries) == 0 || t.count*4 >= len(t.entries)*3 {
		t.grow()
	}
	h64 := r.Hash64(li - uint32(r.ndef))
	h := h64 * 0x9e3779b97f4a7c15
	idx := (h ^ (h >> 32)) & t.mask
	entries := t.entries
	for {
		e := &entries[idx]
		if e.sym == 0 {
			i := Sym(len(l.objSyms))
			if int(i) != len(l.objSyms) {
				panic("too many symbols")
			}
			e.key = h64
			e.sym = i
			e.size = siz
			t.count++
			l.objSyms = append(l.objSyms, objSym{r.objidx, li})
			return i
		}
		if e.key == h64 {
			if siz > e.size {
				l.objSyms[e.sym] = objSym{r.objidx, li}
				e.size = siz
			}
			return e.sym
		}
		idx = (idx + 1) & t.mask
	}
}

func (st *loadState) addHashedSym(r *oReader, li uint32, siz uint32) Sym {
	l := st.l
	t := &st.hashedSyms
	if len(t.entries) == 0 || t.count*4 >= len(t.entries)*3 {
		t.grow()
	}
	hp := r.Hash(li - uint32(r.ndef+r.nhashed64def))
	key := *hp
	idx := binary.LittleEndian.Uint64(key[:8]) & t.mask
	entries := t.entries
	for {
		e := &entries[idx]
		if e.sym == 0 {
			i := Sym(len(l.objSyms))
			if int(i) != len(l.objSyms) {
				panic("too many symbols")
			}
			e.key = key
			e.sym = i
			e.size = siz
			t.count++
			l.objSyms = append(l.objSyms, objSym{r.objidx, li})
			return i
		}
		if e.key == key {
			if siz > e.size {
				l.objSyms[e.sym] = objSym{r.objidx, li}
				e.size = siz
			}
			return e.sym
		}
		idx = (idx + 1) & t.mask
	}
}

// Preload symbols of given kind from an object.
func (st *loadState) preloadSyms(r *oReader, kind int) {
	l := st.l
	switch kind {
	case pkgDef:
		end := uint32(r.ndef)
		l.growAttrBitmaps(len(l.objSyms) + int(end))
		loadingRuntimePkg := r.unit.Lib.Pkg == "runtime"
		for i := uint32(0); i < end; i++ {
			osym := r.Sym(i)
			name := osym.Name(r.Reader)
			v := abiToVer(osym.ABI(), r.version)
			gi := Sym(len(l.objSyms))
			if int(gi) != len(l.objSyms) {
				panic("too many symbols")
			}
			if name != "" && v != r.version {
				l.symsByName[v][nameShard(name)][name] = gi
			}
			l.objSyms = append(l.objSyms, objSym{r.objidx, i})
			r.syms[i] = gi
			flag := osym.Flag()
			flag2 := osym.Flag2()
			if flag&goobj.SymFlagLocal != 0 {
				l.SetAttrLocal(gi, true)
			}
			if flag2&goobj.SymFlagUsedInIface != 0 {
				l.SetAttrUsedInIface(gi, true)
			}
			if len(name) > 0 && (strings.HasPrefix(name, "runtime.") ||
				(loadingRuntimePkg && strings.HasPrefix(name, "type:"))) {
				if bi := goobj.BuiltinIdx(name, int(osym.ABI())); bi != -1 {
					l.builtinSyms[bi] = gi
				}
			}
			if a := int32(osym.Align()); a != 0 && a > l.SymAlign(gi) {
				l.SetSymAlign(gi, a)
			}
			if flag2&goobj.SymFlagWasmExport != 0 {
				l.WasmExports = append(l.WasmExports, gi)
			}
		}
	case hashed64Def:
		start := uint32(r.ndef)
		end := uint32(r.ndef + r.nhashed64def)
		l.growAttrBitmaps(len(l.objSyms) + int(end-start))
		for i := start; i < end; i++ {
			osym := r.Sym(i)
			gi := st.addHashed64Sym(r, i, osym.Siz())
			r.syms[i] = gi
			if flag := osym.Flag(); flag&goobj.SymFlagLocal != 0 {
				l.SetAttrLocal(gi, true)
			}
			if flag2 := osym.Flag2(); flag2 != 0 {
				if flag2&goobj.SymFlagUsedInIface != 0 {
					l.SetAttrUsedInIface(gi, true)
				}
				if flag2&goobj.SymFlagWasmExport != 0 {
					l.WasmExports = append(l.WasmExports, gi)
				}
			}
			if a := int32(osym.Align()); a != 0 && a > l.SymAlign(gi) {
				l.SetSymAlign(gi, a)
			}
		}
	case hashedDef:
		start := uint32(r.ndef + r.nhashed64def)
		end := uint32(r.ndef + r.nhashed64def + r.nhasheddef)
		l.growAttrBitmaps(len(l.objSyms) + int(end-start))
		for i := start; i < end; i++ {
			osym := r.Sym(i)
			gi := st.addHashedSym(r, i, osym.Siz())
			r.syms[i] = gi
			if flag := osym.Flag(); flag&goobj.SymFlagLocal != 0 {
				l.SetAttrLocal(gi, true)
			}
			if flag2 := osym.Flag2(); flag2 != 0 {
				if flag2&goobj.SymFlagUsedInIface != 0 {
					l.SetAttrUsedInIface(gi, true)
				}
				if flag2&goobj.SymFlagWasmExport != 0 {
					l.WasmExports = append(l.WasmExports, gi)
				}
			}
			if a := int32(osym.Align()); a != 0 && a > l.SymAlign(gi) {
				l.SetSymAlign(gi, a)
			}
		}
	case nonPkgDef:
		start := uint32(r.ndef + r.nhashed64def + r.nhasheddef)
		end := uint32(r.ndef + r.nhashed64def + r.nhasheddef + r.NNonpkgdef())
		l.growAttrBitmaps(len(l.objSyms) + int(end-start))
		loadingRuntimePkg := r.unit.Lib.Pkg == "runtime"
		for i := start; i < end; i++ {
			osym := r.Sym(i)
			name := osym.Name(r.Reader)
			v := abiToVer(osym.ABI(), r.version)
			gi := st.addSym(name, v, r, i, nonPkgDef, osym)
			r.syms[i] = gi
			flag := osym.Flag()
			flag2 := osym.Flag2()
			if flag2&(goobj.SymFlagLinkname|goobj.SymFlagLinknameStd) != 0 && r.DataSize(i) == 0 && strings.Contains(name, ".") {
				st.linknameVarRefs = append(st.linknameVarRefs, linknameVarRef{r, name, gi})
			}
			if flag&goobj.SymFlagLocal != 0 {
				l.SetAttrLocal(gi, true)
			}
			if flag2&goobj.SymFlagUsedInIface != 0 {
				l.SetAttrUsedInIface(gi, true)
			}
			if len(name) > 0 && (strings.HasPrefix(name, "runtime.") ||
				(loadingRuntimePkg && strings.HasPrefix(name, "type:"))) {
				if bi := goobj.BuiltinIdx(name, int(osym.ABI())); bi != -1 {
					l.builtinSyms[bi] = gi
				}
			}
			if a := int32(osym.Align()); a != 0 && a > l.SymAlign(gi) {
				l.SetSymAlign(gi, a)
			}
			if flag2&goobj.SymFlagWasmExport != 0 {
				l.WasmExports = append(l.WasmExports, gi)
			}
		}
	default:
		panic("preloadSyms: bad kind")
	}
}

// Add syms, hashed (content-addressable) symbols, non-package symbols, and
// references to external symbols (which are always named).
func (l *Loader) LoadSyms(arch *sys.Arch) {
	// Allocate space for symbols, making a guess as to how much space we need.
	// This function was determined empirically by looking at the cmd/compile on
	// Darwin, and picking factors for hashed and hashed64 syms.
	l.loadingSyms = true
	objs := l.objs[goObjStart:]
	var symSize, maxSyms, hashedSize, hashed64Size int
	var totalPkgDef, totalHashed64, totalHashed, totalNonpkg int
	pkgStarts := make([]Sym, len(objs))
	objH64Pos := make([]int, len(objs))
	objHPos := make([]int, len(objs))
	objNPPos := make([]int, len(objs))
	curGi := Sym(1)
	for oi, r := range objs {
		nonpkg := r.NNonpkgdef()
		pkgStarts[oi] = curGi
		curGi += Sym(r.ndef)
		objH64Pos[oi] = totalHashed64
		objHPos[oi] = totalHashed
		objNPPos[oi] = totalNonpkg
		totalPkgDef += r.ndef
		totalHashed64 += r.nhashed64def
		totalHashed += r.nhasheddef
		totalNonpkg += nonpkg
		symSize += r.ndef + r.nhasheddef/2 + r.nhashed64def/2 + nonpkg
		maxSyms += r.ndef + r.nhasheddef + r.nhashed64def + nonpkg
		hashedSize += r.nhasheddef / 2
		hashed64Size += r.nhashed64def / 2
	}
	if symSize < totalPkgDef+1 {
		symSize = totalPkgDef + 1
	}
	// Index 0 is invalid for symbols.
	l.objSyms = make([]objSym, 1+totalPkgDef, symSize)
	l.growAttrBitmaps(maxSyms + 1)
	if int(curGi) != len(l.objSyms) {
		panic("too many symbols")
	}
	l.npkgsyms = len(l.objSyms)

	st := loadState{
		l:            l,
		hashed64Syms: newHashed64Table(hashed64Size),
	}

	const (
		hFlagLocal       uint8 = 1 << 0
		hFlagUsedInIface uint8 = 1 << 1
		hFlagWasmExport  uint8 = 1 << 2
		hFlagLinknameRef uint8 = 1 << 3
		hFlagStaticOrNil uint8 = 1 << 4
		hFlagInMap       uint8 = 1 << 5
	)
	type hashedWinner struct {
		os    objSym
		flags uint8
		align int32
	}
	type pkgSideEffects struct {
		local       []Sym
		usedInIface []Sym
		aligns      []struct {
			s Sym
			a int32
		}
		builtins []struct {
			bi int
			s  Sym
		}
		wasmExports []Sym
	}
	// Pointer-free (noscan) bucket entries keep Phase 1/2 temporary buffers out of GC scanning.
	type pkgNameEntry struct {
		oi      uint32
		liAndV  uint32 // bit 31 = ver (0 or 1), bits 0..30 = li
	}
	type npScanEntry struct {
		oi      uint32
		li      uint32
		pos     uint32
		align   int32
		builtin int16
		ver     uint8
		flags   uint8
	}
	type npWinner struct {
		os      objSym
		align   int32
		builtin int16
		ver     uint8
		flags   uint8
	}
	type pendingCheckdup struct {
		name  string
		r     *oReader
		li    uint32
		oldr  *oReader
		oldli uint32
	}
	type shardSideEffects struct {
		pkgLocal       []Sym
		pkgUsedInIface []Sym
		pkgAligns      []struct {
			s Sym
			a int32
		}
		pkgBuiltins []struct {
			bi int
			s  Sym
		}
		pkgWasmExports  []Sym
		linknameVarRefs []linknameVarRef
		sizeFixups      []symAndSize
		checkdups       []pendingCheckdup
	}

	h64Uids := make([]uint32, totalHashed64)
	h64Winners := make([]hashedWinner, 1, hashed64Size+1)

	const nHashShards = 8
	hUids := make([]uint32, totalHashed)
	var hShardWinners [nHashShards][]hashedWinner
	var hShardCounts [nHashShards]int

	// Partition objects into up to 8 contiguous chunks balanced by pkgDef+nonPkgDef work,
	// so Phase 1 scans every pkgDef and nonPkgDef symbol once into pointer-free slabs.
	nChunks := runtime.GOMAXPROCS(0)
	if nChunks > nNameShards {
		nChunks = nNameShards
	}
	if nChunks > len(objs) {
		nChunks = len(objs)
	}
	if nChunks < 1 {
		nChunks = 1
	}
	chunkBounds := make([][2]int, nChunks)
	chunkPkg := make([]int, nChunks)
	chunkNP := make([]int, nChunks)
	{
		totalWork := totalPkgDef + totalNonpkg
		oi := 0
		acc := 0
		for c := 0; c < nChunks; c++ {
			lo := oi
			if c == nChunks-1 {
				oi = len(objs)
			} else {
				target := (c + 1) * totalWork / nChunks
				for oi < len(objs) && (oi == lo || acc < target) {
					acc += objs[oi].ndef + objs[oi].NNonpkgdef()
					oi++
				}
			}
			chunkBounds[c] = [2]int{lo, oi}
			var cp, cn int
			for j := lo; j < oi; j++ {
				cp += objs[j].ndef
				cn += objs[j].NNonpkgdef()
			}
			chunkPkg[c] = cp
			chunkNP[c] = cn
		}
	}
	pkgEff := make([]pkgSideEffects, nChunks)
	pkgBuckets := make([][nNameShards][]pkgNameEntry, nChunks)
	npBuckets := make([][nNameShards][]npScanEntry, nChunks)

	// Phase 1: Parallel single-pass scan of pkgDef + nonPkgDef (chunked),
	// alongside hashed64Def and 8-way sharded hashedDef deduplication.
	var wg1 sync.WaitGroup
	wg1.Add(nChunks + 2)

	for c := 0; c < nChunks; c++ {
		lo, hi := chunkBounds[c][0], chunkBounds[c][1]
		go func(c, lo, hi int) {
			defer wg1.Done()
			eff := &pkgEff[c]
			pb := &pkgBuckets[c]
			nb := &npBuckets[c]
			pCap := chunkPkg[c]/nNameShards + 16
			nCap := chunkNP[c]/nNameShards + 16
			pSlab := make([]pkgNameEntry, 0, pCap*nNameShards)
			nSlab := make([]npScanEntry, 0, nCap*nNameShards)
			for sh := 0; sh < nNameShards; sh++ {
				pb[sh] = pSlab[sh*pCap : sh*pCap : (sh+1)*pCap]
				nb[sh] = nSlab[sh*nCap : sh*nCap : (sh+1)*nCap]
			}
			for oi := lo; oi < hi; oi++ {
				r := objs[oi]
				base := pkgStarts[oi]
				end := uint32(r.ndef)
				loadingRuntimePkg := r.unit.Lib.Pkg == "runtime"
				for i := uint32(0); i < end; i++ {
					gi := base + Sym(i)
					l.objSyms[gi] = objSym{r.objidx, i}
					r.syms[i] = gi
					osym := r.Sym(i)
					v := abiToVer(osym.ABI(), r.version)
					name := osym.Name(r.Reader)
					if name != "" && v != r.version {
						sh := nameShard(name)
						pb[sh] = append(pb[sh], pkgNameEntry{oi: uint32(oi), liAndV: i | (uint32(v) << 31)})
					}
					if flag := osym.Flag(); flag&goobj.SymFlagLocal != 0 {
						eff.local = append(eff.local, gi)
					}
					if flag2 := osym.Flag2(); flag2 != 0 {
						if flag2&goobj.SymFlagUsedInIface != 0 {
							eff.usedInIface = append(eff.usedInIface, gi)
						}
						if flag2&goobj.SymFlagWasmExport != 0 {
							eff.wasmExports = append(eff.wasmExports, gi)
						}
					}
					if len(name) > 0 && (strings.HasPrefix(name, "runtime.") ||
						(loadingRuntimePkg && strings.HasPrefix(name, "type:"))) {
						if bi := goobj.BuiltinIdx(name, int(osym.ABI())); bi != -1 {
							eff.builtins = append(eff.builtins, struct {
								bi int
								s  Sym
							}{bi, gi})
						}
					}
					if a := int32(osym.Align()); a != 0 {
						eff.aligns = append(eff.aligns, struct {
							s Sym
							a int32
						}{gi, a})
					}
				}

				nnp := uint32(r.NNonpkgdef())
				if nnp == 0 {
					continue
				}
				startNP := uint32(r.ndef + r.nhashed64def + r.nhasheddef)
				posBase := uint32(objNPPos[oi])
				for k := uint32(0); k < nnp; k++ {
					li := startNP + k
					osym := r.Sym(li)
					name := osym.Name(r.Reader)
					v := abiToVer(osym.ABI(), r.version)
					var flags uint8
					if osym.Flag()&goobj.SymFlagLocal != 0 {
						flags |= hFlagLocal
					}
					if f2 := osym.Flag2(); f2 != 0 {
						if f2&goobj.SymFlagUsedInIface != 0 {
							flags |= hFlagUsedInIface
						}
						if f2&goobj.SymFlagWasmExport != 0 {
							flags |= hFlagWasmExport
						}
						if f2&(goobj.SymFlagLinkname|goobj.SymFlagLinknameStd) != 0 && r.DataSize(li) == 0 && strings.Contains(name, ".") {
							flags |= hFlagLinknameRef
						}
					}
					bi := int16(-1)
					if len(name) > 0 && (strings.HasPrefix(name, "runtime.") ||
						(loadingRuntimePkg && strings.HasPrefix(name, "type:"))) {
						bi = int16(goobj.BuiltinIdx(name, int(osym.ABI())))
					}
					var sh uint32
					var ver8 uint8
					if name == "" || v == r.version {
						flags |= hFlagStaticOrNil
						sh = uint32(oi) & (nNameShards - 1)
					} else {
						sh = nameShard(name)
						ver8 = uint8(v)
					}
					nb[sh] = append(nb[sh], npScanEntry{
						oi:      uint32(oi),
						li:      li,
						pos:     posBase + k,
						align:   int32(osym.Align()),
						builtin: bi,
						ver:     ver8,
						flags:   flags,
					})
				}
			}
		}(c, lo, hi)
	}

	// Hashed64 worker
	go func() {
		defer wg1.Done()
		t := &st.hashed64Syms
		pos := 0
		for _, r := range objs {
			start := uint32(r.ndef)
			end := uint32(r.ndef + r.nhashed64def)
			for i := start; i < end; i++ {
				if t.count*4 >= len(t.entries)*3 {
					t.grow()
				}
				osym := r.Sym(i)
				siz := osym.Siz()
				var hf uint8
				if osym.Flag()&goobj.SymFlagLocal != 0 {
					hf |= hFlagLocal
				}
				if f2 := osym.Flag2(); f2 != 0 {
					if f2&goobj.SymFlagUsedInIface != 0 {
						hf |= hFlagUsedInIface
					}
					if f2&goobj.SymFlagWasmExport != 0 {
						hf |= hFlagWasmExport
					}
				}
				al := int32(osym.Align())
				h64 := r.Hash64(i - start)
				h := h64 * 0x9e3779b97f4a7c15
				entries := t.entries
				mask := uint64(len(entries) - 1)
				idx := (h ^ (h >> 32)) & mask
				for {
					e := &entries[idx]
					if e.sym == 0 {
						uid := Sym(len(h64Winners))
						e.key = h64
						e.sym = uid
						e.size = siz
						t.count++
						h64Winners = append(h64Winners, hashedWinner{
							os:    objSym{r.objidx, i},
							flags: hf,
							align: al,
						})
						h64Uids[pos] = uint32(uid)
						break
					}
					if e.key == h64 {
						w := &h64Winners[e.sym]
						if siz > e.size {
							w.os = objSym{r.objidx, i}
							e.size = siz
						}
						w.flags |= hf
						if al > w.align {
							w.align = al
						}
						h64Uids[pos] = uint32(e.sym)
						break
					}
					idx = (idx + 1) & mask
				}
				pos++
			}
		}
	}()

	// 8-way sharded hashedDef worker
	go func() {
		defer wg1.Done()
		if totalHashed == 0 {
			for sh := 0; sh < nHashShards; sh++ {
				hShardWinners[sh] = make([]hashedWinner, 1)
			}
			return
		}
		shardHint := hashedSize/nHashShards + 16
		var swg sync.WaitGroup
		swg.Add(nHashShards)
		for sh := 0; sh < nHashShards; sh++ {
			go func(sh int) {
				defer swg.Done()
				t := newHashedTable(shardHint)
				winners := make([]hashedWinner, 1, shardHint+1)
				shByte := uint8(sh)
				shTag := uint32(sh) << 28
				for oi, r := range objs {
					nh := r.nhasheddef
					if nh == 0 {
						continue
					}
					startH := uint32(r.ndef + r.nhashed64def)
					posBase := objHPos[oi]
					for k := uint32(0); k < uint32(nh); k++ {
						kp := r.Hash(k)
						if kp[0]&(nHashShards-1) != shByte {
							continue
						}
						key := *kp
						li := startH + k
						osym := r.Sym(li)
						siz := osym.Siz()
						var hf uint8
						if osym.Flag()&goobj.SymFlagLocal != 0 {
							hf |= hFlagLocal
						}
						if f2 := osym.Flag2(); f2 != 0 {
							if f2&goobj.SymFlagUsedInIface != 0 {
								hf |= hFlagUsedInIface
							}
							if f2&goobj.SymFlagWasmExport != 0 {
								hf |= hFlagWasmExport
							}
						}
						al := int32(osym.Align())
						if t.count*4 >= len(t.entries)*3 {
							t.grow()
						}
						entries := t.entries
						mask := uint64(len(entries) - 1)
						idx := (binary.LittleEndian.Uint64(key[:8]) >> 3) & mask
						for {
							e := &entries[idx]
							if e.sym == 0 {
								uid := Sym(len(winners))
								e.key = key
								e.sym = uid
								e.size = siz
								t.count++
								winners = append(winners, hashedWinner{
									os:    objSym{r.objidx, li},
									flags: hf,
									align: al,
								})
								hUids[posBase+int(k)] = shTag | uint32(uid)
								break
							}
							if e.key == key {
								w := &winners[e.sym]
								if siz > e.size {
									w.os = objSym{r.objidx, li}
									e.size = siz
								}
								w.flags |= hf
								if al > w.align {
									w.align = al
								}
								hUids[posBase+int(k)] = shTag | uint32(e.sym)
								break
							}
							idx = (idx + 1) & mask
						}
					}
				}
				hShardWinners[sh] = winners
				hShardCounts[sh] = t.count
			}(sh)
		}
		swg.Wait()
	}()

	wg1.Wait()

	// Phase 2: 8-way parallel sharded insertion of pkgDef + deduplication of nonPkgDef.
	const (
		npTagBit   Sym    = 1 << 31
		npLocalTag uint32 = 1 << 31
	)
	npUids := make([]uint32, totalNonpkg)
	var npWinners [nNameShards][]npWinner
	var shEff [nNameShards]shardSideEffects

	var wg2 sync.WaitGroup
	wg2.Add(nNameShards)
	for sh := 0; sh < nNameShards; sh++ {
		go func(sh int) {
			defer wg2.Done()
			m0 := l.symsByName[0][sh]
			m1 := l.symsByName[1][sh]
			npTotal := 0
			for c := 0; c < nChunks; c++ {
				npTotal += len(npBuckets[c][sh])
				for _, e := range pkgBuckets[c][sh] {
					r := objs[e.oi]
					li := e.liAndV & 0x7fffffff
					name := r.Sym(li).Name(r.Reader)
					gi := pkgStarts[e.oi] + Sym(li)
					if e.liAndV>>31 == 0 {
						m0[name] = gi
					} else {
						m1[name] = gi
					}
				}
			}
			eff := &shEff[sh]
			winners := make([]npWinner, 0, npTotal/2+16)
			shPackedTag := npLocalTag | (uint32(sh) << 28)
			strictDups := l.flags&FlagStrictDups != 0
			for c := 0; c < nChunks; c++ {
				for _, e := range npBuckets[c][sh] {
					r := objs[e.oi]
					li := e.li
					osym := r.Sym(li)
					if e.flags&hFlagStaticOrNil != 0 {
						uid := uint32(len(winners))
						winners = append(winners, npWinner{
							os:      objSym{r.objidx, li},
							align:   e.align,
							builtin: e.builtin,
							flags:   e.flags & (hFlagLocal | hFlagUsedInIface | hFlagWasmExport),
						})
						npUids[e.pos] = shPackedTag | uid
						if e.flags&hFlagLinknameRef != 0 {
							eff.linknameVarRefs = append(eff.linknameVarRefs, linknameVarRef{r, osym.Name(r.Reader), npTagBit | Sym(uid)})
						}
						continue
					}
					name := osym.Name(r.Reader)
					m := m0
					if e.ver != 0 {
						m = m1
					}
					oldi, existed := m[name]
					if !existed {
						uid := uint32(len(winners))
						m[name] = npTagBit | Sym(uid)
						winners = append(winners, npWinner{
							os:      objSym{r.objidx, li},
							align:   e.align,
							builtin: e.builtin,
							ver:     e.ver,
							flags:   (e.flags & (hFlagLocal | hFlagUsedInIface | hFlagWasmExport)) | hFlagInMap,
						})
						npUids[e.pos] = shPackedTag | uid
						if e.flags&hFlagLinknameRef != 0 {
							eff.linknameVarRefs = append(eff.linknameVarRefs, linknameVarRef{r, name, npTagBit | Sym(uid)})
						}
						continue
					}

					var oldOS *objSym
					var w *npWinner
					if oldi&npTagBit != 0 {
						uid := uint32(oldi &^ npTagBit)
						w = &winners[uid]
						oldOS = &w.os
						npUids[e.pos] = shPackedTag | uid
					} else {
						oldOS = &l.objSyms[oldi]
						npUids[e.pos] = uint32(oldi)
					}

					sz := int64(osym.Siz())
					oldr := l.objs[oldOS.objidx]
					oldli := oldOS.s
					oldsym := oldr.Sym(oldli)
					oldsz := int64(oldsym.Siz())

					if osym.Dupok() {
						if oldsym.Dupok() {
							if strictDups && oldsym.WeakDef() == osym.WeakDef() {
								eff.checkdups = append(eff.checkdups, pendingCheckdup{name, r, li, oldr, oldli})
							}
							if oldsym.WeakDef() != osym.WeakDef() {
								if oldsym.WeakDef() {
									*oldOS = objSym{r.objidx, li}
								}
							} else if oldsz < sz {
								*oldOS = objSym{r.objidx, li}
							}
						}
					} else if oldsym.Dupok() {
						*oldOS = objSym{r.objidx, li}
					} else {
						oldtyp := sym.AbiSymKindToSymKind[objabi.SymKind(oldsym.Type())]
						newtyp := sym.AbiSymKindToSymKind[objabi.SymKind(osym.Type())]
						newIsText := newtyp.IsText()
						oldHasContent := oldr.DataSize(oldli) != 0
						newHasContent := r.DataSize(li) != 0
						oldIsBSS := oldtyp.IsData() && !oldHasContent
						newIsBSS := newtyp.IsData() && !newHasContent
						switch {
						case newIsText && oldIsBSS,
							newHasContent && oldIsBSS,
							newIsBSS && oldIsBSS && sz > oldsz:
							*oldOS = objSym{r.objidx, li}
							if oldsz > sz {
								eff.sizeFixups = append(eff.sizeFixups, symAndSize{oldi, uint32(oldsz)})
							}
						case newIsBSS:
							if sz > oldsz {
								eff.sizeFixups = append(eff.sizeFixups, symAndSize{oldi, uint32(sz)})
							}
						default:
							log.Fatalf("duplicated definition of symbol %s, from %s (type %s size %d) and %s (type %s size %d)", name, r.unit.Lib.Pkg, newtyp, sz, oldr.unit.Lib.Pkg, oldtyp, oldsz)
						}
					}

					if e.flags&hFlagLinknameRef != 0 {
						eff.linknameVarRefs = append(eff.linknameVarRefs, linknameVarRef{r, name, oldi})
					}
					if w != nil {
						w.flags |= e.flags & (hFlagLocal | hFlagUsedInIface | hFlagWasmExport)
						if e.align > w.align {
							w.align = e.align
						}
						if e.builtin >= 0 {
							w.builtin = e.builtin
						}
					} else {
						if e.flags&hFlagLocal != 0 {
							eff.pkgLocal = append(eff.pkgLocal, oldi)
						}
						if e.flags&hFlagUsedInIface != 0 {
							eff.pkgUsedInIface = append(eff.pkgUsedInIface, oldi)
						}
						if e.flags&hFlagWasmExport != 0 {
							eff.pkgWasmExports = append(eff.pkgWasmExports, oldi)
						}
						if e.align != 0 {
							eff.pkgAligns = append(eff.pkgAligns, struct {
								s Sym
								a int32
							}{oldi, e.align})
						}
						if e.builtin >= 0 {
							eff.pkgBuiltins = append(eff.pkgBuiltins, struct {
								bi int
								s  Sym
							}{int(e.builtin), oldi})
						}
					}
				}
			}
			npWinners[sh] = winners
		}(sh)
	}
	wg2.Wait()

	pkgBuckets = nil
	npBuckets = nil

	// Phase 3: Assign global Sym IDs in strict upstream first-seen (object,
	// local-index) order for hashed and nonPkgDef symbols, then scatter
	// l.objSyms, symsByName final IDs, and r.syms in parallel across 8 workers.
	baseH64 := Sym(len(l.objSyms))
	cur := baseH64 + Sym(len(h64Winners)-1)
	var hFinalSym [nHashShards][]Sym
	totalHashedUnique := 0
	for sh := 0; sh < nHashShards; sh++ {
		hFinalSym[sh] = make([]Sym, len(hShardWinners[sh]))
		totalHashedUnique += hShardCounts[sh]
	}
	for _, packed := range hUids {
		hsh := (packed >> 28) & (nHashShards - 1)
		uid := packed & 0x0fffffff
		if hFinalSym[hsh][uid] == 0 {
			hFinalSym[hsh][uid] = cur
			cur++
		}
	}
	var npFinalSym [nNameShards][]Sym
	for sh := 0; sh < nNameShards; sh++ {
		npFinalSym[sh] = make([]Sym, len(npWinners[sh]))
	}
	for _, packed := range npUids {
		if packed&npLocalTag == 0 {
			continue
		}
		nsh := (packed >> 28) & (nNameShards - 1)
		uid := packed & 0x0fffffff
		if npFinalSym[nsh][uid] == 0 {
			npFinalSym[nsh][uid] = cur
			cur++
		}
	}
	finalN := int(cur)
	if Sym(finalN) != cur {
		panic("too many symbols")
	}
	if finalN > cap(l.objSyms) {
		newOS := make([]objSym, finalN)
		copy(newOS, l.objSyms)
		l.objSyms = newOS
	} else {
		l.objSyms = l.objSyms[:finalN]
	}
	l.growAttrBitmaps(finalN + 1)

	var wg3 sync.WaitGroup
	wg3.Add(nNameShards)
	for sh := 0; sh < nNameShards; sh++ {
		go func(sh int) {
			defer wg3.Done()
			if sh == 0 {
				for uid := 1; uid < len(h64Winners); uid++ {
					l.objSyms[baseH64+Sym(uid-1)] = h64Winners[uid].os
				}
			}
			{
				finalSym := hFinalSym[sh]
				winners := hShardWinners[sh]
				for uid := 1; uid < len(winners); uid++ {
					l.objSyms[finalSym[uid]] = winners[uid].os
				}
			}
			{
				finalSym := npFinalSym[sh]
				winners := npWinners[sh]
				m0 := l.symsByName[0][sh]
				m1 := l.symsByName[1][sh]
				for uid := range winners {
					w := &winners[uid]
					gi := finalSym[uid]
					l.objSyms[gi] = w.os
					if w.flags&hFlagInMap != 0 {
						r := l.objs[w.os.objidx]
						name := r.Sym(w.os.s).Name(r.Reader)
						if w.ver == 0 {
							m0[name] = gi
						} else {
							m1[name] = gi
						}
					}
				}
			}
			if sh < nChunks {
				lo, hi := chunkBounds[sh][0], chunkBounds[sh][1]
				for oi := lo; oi < hi; oi++ {
					r := objs[oi]
					if n64 := r.nhashed64def; n64 > 0 {
						start64 := uint32(r.ndef)
						rSyms64 := r.syms[start64 : start64+uint32(n64)]
						uids64 := h64Uids[objH64Pos[oi] : objH64Pos[oi]+n64]
						_ = rSyms64[n64-1]
						for j, uid := range uids64 {
							rSyms64[j] = baseH64 + Sym(uid-1)
						}
					}
					if nh := r.nhasheddef; nh > 0 {
						startH := uint32(r.ndef + r.nhashed64def)
						rSymsH := r.syms[startH : startH+uint32(nh)]
						uidsH := hUids[objHPos[oi] : objHPos[oi]+nh]
						_ = rSymsH[nh-1]
						for j, packed := range uidsH {
							hsh := (packed >> 28) & (nHashShards - 1)
							uid := packed & 0x0fffffff
							rSymsH[j] = hFinalSym[hsh][uid]
						}
					}
					if nnp := r.NNonpkgdef(); nnp > 0 {
						startNP := uint32(r.ndef + r.nhashed64def + r.nhasheddef)
						rSymsNP := r.syms[startNP : startNP+uint32(nnp)]
						uidsNP := npUids[objNPPos[oi] : objNPPos[oi]+nnp]
						_ = rSymsNP[nnp-1]
						for j, packed := range uidsNP {
							if packed&npLocalTag != 0 {
								nsh := (packed >> 28) & (nNameShards - 1)
								uid := packed & 0x0fffffff
								rSymsNP[j] = npFinalSym[nsh][uid]
							} else {
								rSymsNP[j] = Sym(packed)
							}
						}
					}
				}
			}
		}(sh)
	}
	wg3.Wait()

	// Deterministic serial side-effect application (flags, aligns, builtins, linknames, fixups).
	for c := 0; c < nChunks; c++ {
		eff := &pkgEff[c]
		for _, s := range eff.local {
			l.SetAttrLocal(s, true)
		}
		for _, s := range eff.usedInIface {
			l.SetAttrUsedInIface(s, true)
		}
		for _, b := range eff.builtins {
			l.builtinSyms[b.bi] = b.s
		}
		for _, al := range eff.aligns {
			if al.a > l.SymAlign(al.s) {
				l.SetSymAlign(al.s, al.a)
			}
		}
		l.WasmExports = append(l.WasmExports, eff.wasmExports...)
	}
	for uid := 1; uid < len(h64Winners); uid++ {
		w := &h64Winners[uid]
		if w.flags == 0 && w.align == 0 {
			continue
		}
		gi := baseH64 + Sym(uid-1)
		if w.flags&hFlagLocal != 0 {
			l.SetAttrLocal(gi, true)
		}
		if w.flags&hFlagUsedInIface != 0 {
			l.SetAttrUsedInIface(gi, true)
		}
		if w.flags&hFlagWasmExport != 0 {
			l.WasmExports = append(l.WasmExports, gi)
		}
		if w.align != 0 && w.align > l.SymAlign(gi) {
			l.SetSymAlign(gi, w.align)
		}
	}
	for sh := 0; sh < nHashShards; sh++ {
		finalSym := hFinalSym[sh]
		winners := hShardWinners[sh]
		for uid := 1; uid < len(winners); uid++ {
			w := &winners[uid]
			if w.flags == 0 && w.align == 0 {
				continue
			}
			gi := finalSym[uid]
			if w.flags&hFlagLocal != 0 {
				l.SetAttrLocal(gi, true)
			}
			if w.flags&hFlagUsedInIface != 0 {
				l.SetAttrUsedInIface(gi, true)
			}
			if w.flags&hFlagWasmExport != 0 {
				l.WasmExports = append(l.WasmExports, gi)
			}
			if w.align != 0 && w.align > l.SymAlign(gi) {
				l.SetSymAlign(gi, w.align)
			}
		}
	}
	for sh := 0; sh < nNameShards; sh++ {
		finalSym := npFinalSym[sh]
		winners := npWinners[sh]
		for uid := range winners {
			w := &winners[uid]
			if w.flags&(hFlagLocal|hFlagUsedInIface|hFlagWasmExport) == 0 && w.align == 0 && w.builtin < 0 {
				continue
			}
			gi := finalSym[uid]
			if w.flags&hFlagLocal != 0 {
				l.SetAttrLocal(gi, true)
			}
			if w.flags&hFlagUsedInIface != 0 {
				l.SetAttrUsedInIface(gi, true)
			}
			if w.flags&hFlagWasmExport != 0 {
				l.WasmExports = append(l.WasmExports, gi)
			}
			if w.align != 0 && w.align > l.SymAlign(gi) {
				l.SetSymAlign(gi, w.align)
			}
			if w.builtin >= 0 {
				l.builtinSyms[w.builtin] = gi
			}
		}
		eff := &shEff[sh]
		for _, s := range eff.pkgLocal {
			l.SetAttrLocal(s, true)
		}
		for _, s := range eff.pkgUsedInIface {
			l.SetAttrUsedInIface(s, true)
		}
		for _, b := range eff.pkgBuiltins {
			l.builtinSyms[b.bi] = b.s
		}
		for _, al := range eff.pkgAligns {
			if al.a > l.SymAlign(al.s) {
				l.SetSymAlign(al.s, al.a)
			}
		}
		l.WasmExports = append(l.WasmExports, eff.pkgWasmExports...)
		for _, vr := range eff.linknameVarRefs {
			gi := vr.sym
			if gi&npTagBit != 0 {
				gi = finalSym[gi&^npTagBit]
			}
			l.checkLinkname(vr.pkg, vr.name, gi)
		}
		for _, sf := range eff.sizeFixups {
			gi := sf.sym
			if gi&npTagBit != 0 {
				gi = finalSym[gi&^npTagBit]
			}
			l.sizeFixups = append(l.sizeFixups, symAndSize{gi, sf.size})
		}
		for _, cd := range eff.checkdups {
			l.checkdupObj(cd.name, cd.r, cd.li, cd.oldr, cd.oldli)
		}
	}
	if len(l.WasmExports) > 1 {
		slices.Sort(l.WasmExports)
	}
	l.nhashedsyms = st.hashed64Syms.count + totalHashedUnique

	// Parallel loadObjRefs: populate r.pkg and resolve existing non-package refs
	// read-only in parallel, then serially create only the rare missing external refs
	// in exact object order, then apply RefFlags in parallel.
	type missingRef struct {
		li         uint32
		name       string
		v          int
		checkLink  bool
		local      bool
		usedInIfc  bool
	}
	missing := make([][]missingRef, len(objs))
	nRefWorkers := runtime.GOMAXPROCS(0)
	if nRefWorkers > 16 {
		nRefWorkers = 16
	}
	if nRefWorkers < 1 {
		nRefWorkers = 1
	}
	{
		var nextObj atomic.Int64
		var rwg sync.WaitGroup
		rwg.Add(nRefWorkers)
		for rw := 0; rw < nRefWorkers; rw++ {
			go func() {
				defer rwg.Done()
				for {
					oi := int(nextObj.Add(1) - 1)
					if oi >= len(objs) {
						break
					}
					r := objs[oi]
					ndef := uint32(r.NAlldef())
					fromAsm := r.FromAssembly()
					var miss []missingRef
					for i, n := uint32(0), uint32(r.NNonpkgref()); i < n; i++ {
						osym := r.Sym(ndef + i)
						name := osym.Name(r.Reader)
						v := abiToVer(osym.ABI(), r.version)
						chk := osym.IsLinkname() || osym.IsLinknameStd() || fromAsm
						loc := osym.Local()
						uif := osym.UsedInIface()
						gi := l.Lookup(name, v)
						if gi == 0 {
							miss = append(miss, missingRef{
								li:        ndef + i,
								name:      name,
								v:         v,
								checkLink: chk,
								local:     loc,
								usedInIfc: uif,
							})
							continue
						}
						r.syms[ndef+i] = gi
						if chk {
							l.checkLinkname(r, name, gi)
						}
						if loc {
							l.TryMarkLocal(gi)
						}
						if uif {
							l.TryMarkUsedInIface(gi)
						}
					}
					if len(miss) > 0 {
						missing[oi] = miss
					}
					npkg := r.NPkg()
					r.pkg = make([]uint32, npkg)
					for i := 1; i < npkg; i++ {
						pkg := r.Pkg(i)
						objidx, ok := l.objByPkg[pkg]
						if !ok {
							log.Fatalf("%v: reference to nonexistent package %s", r.unit.Lib, pkg)
						}
						r.pkg[i] = objidx
					}
				}
			}()
		}
		rwg.Wait()

		// Deterministic serial creation for missing external refs only.
		for oi, miss := range missing {
			if len(miss) == 0 {
				continue
			}
			r := objs[oi]
			for _, m := range miss {
				gi := l.LookupOrCreateSym(m.name, m.v)
				r.syms[m.li] = gi
				if m.checkLink {
					l.checkLinkname(r, m.name, gi)
				}
				if m.local {
					l.SetAttrLocal(gi, true)
				}
				if m.usedInIfc {
					l.SetAttrUsedInIface(gi, true)
				}
			}
		}

		// Parallel RefFlags pass now that all r.syms and r.pkg are populated.
		nextObj.Store(0)
		rwg.Add(nRefWorkers)
		for rw := 0; rw < nRefWorkers; rw++ {
			go func() {
				defer rwg.Done()
				for {
					oi := int(nextObj.Add(1) - 1)
					if oi >= len(objs) {
						break
					}
					r := objs[oi]
					for i, n := 0, r.NRefFlags(); i < n; i++ {
						rf := r.RefFlags(i)
						gi := l.resolve(r, rf.Sym())
						if rf.Flag2()&goobj.SymFlagUsedInIface != 0 {
							l.TryMarkUsedInIface(gi)
						}
					}
				}
			}()
		}
		rwg.Wait()
	}

	for _, sf := range l.sizeFixups {
		pp := l.cloneToExternal(sf.sym)
		pp.size = int64(sf.size)
	}
	l.loadingSyms = false
	capSyms := l.NSym() + max(l.NSym()/6, 4096)
	l.values = make([]int64, l.NSym(), capSyms)
	l.outer = make([]Sym, l.NSym(), capSyms)
}

func loadObjRefs(l *Loader, r *oReader, arch *sys.Arch) {
	// load non-package refs
	ndef := uint32(r.NAlldef())
	for i, n := uint32(0), uint32(r.NNonpkgref()); i < n; i++ {
		osym := r.Sym(ndef + i)
		name := osym.Name(r.Reader)
		v := abiToVer(osym.ABI(), r.version)
		gi := l.LookupOrCreateSym(name, v)
		r.syms[ndef+i] = gi
		if osym.IsLinkname() || osym.IsLinknameStd() || r.FromAssembly() {
			// Check if a linkname reference is allowed.
			// Only check references (pull), not definitions (push),
			// so push is always allowed.
			// Linkname is always a non-package reference.
			l.checkLinkname(r, name, gi)
		}
		if osym.Local() {
			l.SetAttrLocal(gi, true)
		}
		if osym.UsedInIface() {
			l.SetAttrUsedInIface(gi, true)
		}
	}

	// referenced packages
	npkg := r.NPkg()
	r.pkg = make([]uint32, npkg)
	for i := 1; i < npkg; i++ { // PkgIdx 0 is a dummy invalid package
		pkg := r.Pkg(i)
		objidx, ok := l.objByPkg[pkg]
		if !ok {
			log.Fatalf("%v: reference to nonexistent package %s", r.unit.Lib, pkg)
		}
		r.pkg[i] = objidx
	}

	// load flags of package refs
	for i, n := 0, r.NRefFlags(); i < n; i++ {
		rf := r.RefFlags(i)
		gi := l.resolve(r, rf.Sym())
		if rf.Flag2()&goobj.SymFlagUsedInIface != 0 {
			l.SetAttrUsedInIface(gi, true)
		}
	}
}

func abiToVer(abi uint16, localSymVersion int) int {
	var v int
	if abi == goobj.SymABIstatic {
		// Static
		v = localSymVersion
	} else if abiver := sym.ABIToVersion(obj.ABI(abi)); abiver != -1 {
		// Note that data symbols are "ABI0", which maps to version 0.
		v = abiver
	} else {
		log.Fatalf("invalid symbol ABI: %d", abi)
	}
	return v
}

// A list of blocked linknames. Some linknames are allowed only
// in specific packages. This maps symbol names to allowed packages.
// If a name is not in this map, it is allowed iff the definition
// has a linkname (push).
// If a name is in this map, it is allowed only in listed packages,
// even if it has a linknamed definition.
var blockedLinknames = map[string][]string{
	// fips info
	"go:fipsinfo": {"crypto/internal/fips140/check"},
	// New internal linknames in Go 1.24
	// Pushed from runtime
	"crypto/internal/fips140.fatal":         {"crypto/internal/fips140"},
	"crypto/internal/fips140.getIndicator":  {"crypto/internal/fips140"},
	"crypto/internal/fips140.setIndicator":  {"crypto/internal/fips140"},
	"crypto/internal/sysrand.fatal":         {"crypto/internal/sysrand"},
	"crypto/rand.fatal":                     {"crypto/rand"},
	"internal/runtime/maps.errNilAssign":    {"internal/runtime/maps"},
	"internal/runtime/maps.fatal":           {"internal/runtime/maps"},
	"internal/runtime/maps.newarray":        {"internal/runtime/maps"},
	"internal/runtime/maps.newobject":       {"internal/runtime/maps"},
	"internal/runtime/maps.rand":            {"internal/runtime/maps"},
	"internal/runtime/maps.typedmemclr":     {"internal/runtime/maps"},
	"internal/runtime/maps.typedmemmove":    {"internal/runtime/maps"},
	"internal/sync.fatal":                   {"internal/sync"},
	"internal/sync.runtime_canSpin":         {"internal/sync"},
	"internal/sync.runtime_doSpin":          {"internal/sync"},
	"internal/sync.runtime_nanotime":        {"internal/sync"},
	"internal/sync.runtime_Semrelease":      {"internal/sync"},
	"internal/sync.runtime_SemacquireMutex": {"internal/sync"},
	"internal/sync.throw":                   {"internal/sync"},
	"internal/synctest.Run":                 {"internal/synctest"},
	"internal/synctest.Wait":                {"internal/synctest"},
	"internal/synctest.acquire":             {"internal/synctest"},
	"internal/synctest.release":             {"internal/synctest"},
	"internal/synctest.inBubble":            {"internal/synctest"},
	"runtime.getStaticuint64s":              {"reflect"},
	"sync.runtime_SemacquireWaitGroup":      {"sync"},
	"time.runtimeNow":                       {"time"},
	"time.runtimeNano":                      {"time"},
	// Pushed to runtime from internal/runtime/maps
	// (other map functions are already linknamed in Go 1.23)
	"runtime.mapaccess1":         {"runtime"},
	"runtime.mapaccess1_fast32":  {"runtime"},
	"runtime.mapaccess1_fast64":  {"runtime"},
	"runtime.mapaccess1_faststr": {"runtime"},
	"runtime.mapdelete_fast32":   {"runtime"},
	"runtime.mapdelete_fast64":   {"runtime"},
	"runtime.mapdelete_faststr":  {"runtime"},
	// New internal linknames in Go 1.25
	// Pushed from runtime
	"internal/cpu.riscvHWProbe":                      {"internal/cpu"},
	"internal/runtime/cgroup.throw":                  {"internal/runtime/cgroup"},
	"internal/runtime/maps.typeString":               {"internal/runtime/maps"},
	"internal/synctest.associate":                    {"internal/synctest"},
	"internal/synctest.disassociate":                 {"internal/synctest"},
	"internal/synctest.isAssociated":                 {"internal/synctest"},
	"runtime/trace.runtime_readTrace":                {"runtime/trace"},
	"runtime/trace.runtime_traceClockUnitsPerSecond": {"runtime/trace"},
	"sync_test.runtime_blockUntilEmptyCleanupQueue":  {"sync_test"},
	"time.runtimeIsBubbled":                          {"time"},
	"unique.runtime_blockUntilEmptyCleanupQueue":     {"unique"},
	// Others
	"net.newWindowsFile":                   {"net"},              // pushed from os
	"testing/synctest.testingSynctestTest": {"testing/synctest"}, // pushed from testing
	// New internal linknames in Go 1.26
	// Pushed from runtime
	"crypto/fips140.isBypassed":                    {"crypto/fips140"},
	"crypto/fips140.setBypass":                     {"crypto/fips140"},
	"crypto/fips140.unsetBypass":                   {"crypto/fips140"},
	"crypto/subtle.setDITEnabled":                  {"crypto/subtle"},
	"crypto/subtle.setDITDisabled":                 {"crypto/subtle"},
	"internal/cpu.sysctlbynameBytes":               {"internal/cpu"},
	"internal/cpu.sysctlbynameInt32":               {"internal/cpu"},
	"runtime.pprof_goroutineLeakProfileWithLabels": {"runtime/pprof"},
	"runtime/pprof.runtime_goroutineLeakGC":        {"runtime/pprof"},
	"runtime/pprof.runtime_goroutineleakcount":     {"runtime/pprof"},
	"runtime/secret.appendSignalStacks":            {"runtime/secret"},
	"runtime/secret.count":                         {"runtime/secret"},
	"runtime/secret.dec":                           {"runtime/secret"},
	"runtime/secret.eraseSecrets":                  {"runtime/secret"},
	"runtime/secret.getStack":                      {"runtime/secret"},
	"runtime/secret.inc":                           {"runtime/secret"},
	"syscall.rawsyscalln":                          {"syscall"},
	"syscall.runtimeClearenv":                      {"syscall"},
	"syscall.syscalln":                             {"syscall"},
	// Others
	"crypto/internal/rand.SetTestingReader": {"testing/cryptotest"}, // pushed from crypto/internal/rand
	"testing.checkParallel":                 {"testing/cryptotest"}, // pushed from testing
	"runtime.addmoduledata":                 {},                     // assembly symbol, disallow all packages
}

// check if a linkname reference to symbol s from refpkg is allowed
func (l *Loader) checkLinkname(refpkg *oReader, name string, s Sym) {
	if l.flags&FlagCheckLinkname == 0 {
		return
	}

	pkg := refpkg.unit.Lib.Pkg
	error := func() {
		log.Fatalf("%s: invalid reference to %s", pkg, name)
	}
	pkgs, ok := blockedLinknames[name]
	if ok {
		for _, p := range pkgs {
			if pkg == p {
				return // pkg is allowed
			}
			// crypto/internal/fips140/vX.Y.Z/... is the frozen version of
			// crypto/internal/fips140/... and is similarly allowed.
			if strings.HasPrefix(pkg, "crypto/internal/fips140/v") {
				parts := strings.Split(pkg, "/")
				parts = append(parts[:3], parts[4:]...)
				pkg := strings.Join(parts, "/")
				if pkg == p {
					return
				}
			}
		}
		error()
	}
	r, li := l.toLocal(s)
	if r == l.extReader { // referencing external symbol is okay
		return
	}
	if !r.Std() { // For now, only check for symbols defined in std
		return
	}
	if r.unit.Lib.Pkg == pkg { // assembly reference from same package
		return
	}
	osym := r.Sym(li)
	if r.FromAssembly() && !osym.IsLinknameStd() && !osym.IsLinkname() {
		if strings.HasPrefix(name, pkg) {
			// Allow if by name it is pushed to pkg, e.g. in package a,
			// an assembly function is defined as b.F, then it is allowed
			// to be used in package b.
			return
		}
		if !strings.Contains(name, ".") {
			// Symbol without "." in its name is meant to be accessed
			// in non-Go code. Usually non-Go access is not checked, but
			// it can also be from Go code via assembly or linkname.
			// Notable member of the hall of shame is
			// github.com/ebitengine/purego accessing crosscall2.
			return
		}
		// For an assembly symbol, check if there is a linkname applied
		// to its ABI wrapper.
		if !buildcfg.Experiment.RegabiWrappers {
			// If ABI wrapper is not enabled (i.e. non-regabi platform),
			// permit for now, as there is no good way to check.
			return
		}
		otherABI := 1 - abiToVer(osym.ABI(), r.version) // for now, we only have ABI 0 and 1
		w := l.Lookup(name, otherABI)                   // TODO: use an aux symbol instead of name lookup?
		if w != 0 {
			r, li = l.toLocal(w)
			osym = r.Sym(li)
		}
	}
	if osym.IsLinknameStd() {
		// It is pushed with linknamestd. Allow only pulls from the
		// standard library.
		if refpkg.Std() {
			return
		}
	}
	if osym.IsLinkname() {
		// Allow if the def has a linkname (push).
		return
	}
	error()
}

// TopLevelSym tests a symbol (by name and kind) to determine whether
// the symbol first class sym (participating in the link) or is an
// anonymous aux or sub-symbol containing some sub-part or payload of
// another symbol.
func (l *Loader) TopLevelSym(s Sym) bool {
	return topLevelSym(l.SymName(s), l.SymType(s))
}

// topLevelSym tests a symbol name and kind to determine whether
// the symbol first class sym (participating in the link) or is an
// anonymous aux or sub-symbol containing some sub-part or payload of
// another symbol.
func topLevelSym(sname string, skind sym.SymKind) bool {
	if sname != "" {
		return true
	}
	switch skind {
	case sym.SDWARFFCN, sym.SDWARFABSFCN, sym.SDWARFTYPE, sym.SDWARFCONST, sym.SDWARFCUINFO, sym.SDWARFRANGE, sym.SDWARFLOC, sym.SDWARFLINES, sym.SGOFUNC:
		return true
	default:
		return false
	}
}

// cloneToExternal takes the existing object file symbol (symIdx)
// and creates a new external symbol payload that is a clone with
// respect to name, version, type, relocations, etc. The idea here
// is that if the linker decides it wants to update the contents of
// a symbol originally discovered as part of an object file, it's
// easier to do this if we make the updates to an external symbol
// payload.
func (l *Loader) cloneToExternal(symIdx Sym) *extSymPayload {
	if l.IsExternal(symIdx) {
		panic("sym is already external, no need for clone")
	}

	// Read the particulars from object.
	r, li := l.toLocal(symIdx)
	osym := r.Sym(li)
	sname := osym.Name(r.Reader)
	sver := abiToVer(osym.ABI(), r.version)
	skind := sym.AbiSymKindToSymKind[objabi.SymKind(osym.Type())]

	// Create new symbol, update version and kind.
	pi := l.newPayload(sname, sver)
	pp := l.payloads[pi]
	pp.kind = skind
	pp.ver = sver
	pp.size = int64(osym.Siz())
	pp.objidx = r.objidx

	// If this is a def, then copy the guts. We expect this case
	// to be very rare (one case it may come up is with -X).
	if li < uint32(r.NAlldef()) {

		// Copy relocations
		relocs := l.Relocs(symIdx)
		pp.relocs = make([]goobj.Reloc, relocs.Count())
		for i := range pp.relocs {
			// Copy the relocs slice.
			// Convert local reference to global reference.
			rel := relocs.At(i)
			pp.relocs[i].Set(rel.Off(), rel.Siz(), uint16(rel.Type()), rel.Add(), goobj.SymRef{PkgIdx: 0, SymIdx: uint32(rel.Sym())})
		}

		// Copy data
		pp.data = r.Data(li)
	}

	// If we're overriding a data symbol, collect the associated
	// Gotype, so as to propagate it to the new symbol.
	auxs := r.Auxs(li)
	pp.auxs = auxs

	// Install new payload to global index space.
	// (This needs to happen at the end, as the accessors above
	// need to access the old symbol content.)
	l.objSyms[symIdx] = objSym{l.extReader.objidx, uint32(pi)}
	l.extReader.syms = append(l.extReader.syms, symIdx)

	// Some attributes were encoded in the object file. Copy them over.
	l.SetAttrDuplicateOK(symIdx, r.Sym(li).Dupok())
	l.SetAttrShared(symIdx, r.Shared())
	if r.IsContentHashed(li) {
		l.contentHashed[symIdx] = true
	}

	return pp
}

// Copy the payload of symbol src to dst. Both src and dst must be external
// symbols.
// The intended use case is that when building/linking against a shared library,
// where we do symbol name mangling, the Go object file may have reference to
// the original symbol name whereas the shared library provides a symbol with
// the mangled name. When we do mangling, we copy payload of mangled to original.
func (l *Loader) CopySym(src, dst Sym) {
	if !l.IsExternal(dst) {
		panic("dst is not external") //l.newExtSym(l.SymName(dst), l.SymVersion(dst))
	}
	if !l.IsExternal(src) {
		panic("src is not external") //l.cloneToExternal(src)
	}
	l.payloads[l.extIndex(dst)] = l.payloads[l.extIndex(src)]
	l.SetSymPkg(dst, l.SymPkg(src))
	// TODO: other attributes?
}

// CreateExtSym creates a new external symbol with the specified name
// without adding it to any lookup tables, returning a Sym index for it.
func (l *Loader) CreateExtSym(name string, ver int) Sym {
	return l.newExtSym(name, ver)
}

// CreateStaticSym creates a new static symbol with the specified name
// without adding it to any lookup tables, returning a Sym index for it.
func (l *Loader) CreateStaticSym(name string) Sym {
	// Assign a new unique negative version -- this is to mark the
	// symbol so that it is not included in the name lookup table.
	l.anonVersion--
	return l.newExtSym(name, l.anonVersion)
}

func (l *Loader) FreeSym(i Sym) {
	if l.IsExternal(i) {
		pp := l.getPayload(i)
		*pp = extSymPayload{}
	}
}

// relocId is essentially a <S,R> tuple identifying the Rth
// relocation of symbol S.
type relocId struct {
	sym  Sym
	ridx int
}

// SetRelocVariant sets the 'variant' property of a relocation on
// some specific symbol.
func (l *Loader) SetRelocVariant(s Sym, ri int, v sym.RelocVariant) {
	// sanity check
	if relocs := l.Relocs(s); ri >= relocs.Count() {
		panic("invalid relocation ID")
	}
	if l.relocVariant == nil {
		l.relocVariant = make(map[relocId]sym.RelocVariant)
	}
	if v != 0 {
		l.relocVariant[relocId{s, ri}] = v
	} else {
		delete(l.relocVariant, relocId{s, ri})
	}
}

// RelocVariant returns the 'variant' property of a relocation on
// some specific symbol.
func (l *Loader) RelocVariant(s Sym, ri int) sym.RelocVariant {
	return l.relocVariant[relocId{s, ri}]
}

// UndefinedRelocTargets iterates through the global symbol index
// space, looking for symbols with relocations targeting undefined
// references. The linker's loadlib method uses this to determine if
// there are unresolved references to functions in system libraries
// (for example, libgcc.a), presumably due to CGO code. Return value
// is a pair of lists of loader.Sym's. First list corresponds to the
// corresponding to the undefined symbols themselves, the second list
// is the symbol that is making a reference to the undef. The "limit"
// param controls the maximum number of results returned; if "limit"
// is -1, then all undefs are returned.
func (l *Loader) UndefinedRelocTargets(limit int) ([]Sym, []Sym) {
	result, fromr := []Sym{}, []Sym{}
	// Only external symbols (objidx == extObj) can have SymType == sym.SXREF;
	// Go object symbols use sym.AbiSymKindToSymKind which never yields SXREF.
	hasUndef := false
	for _, pp := range l.payloads {
		if pp != nil && pp.kind == sym.SXREF && pp.name != ".got" {
			hasUndef = true
			break
		}
	}
	if !hasUndef {
		return result, fromr
	}
outerloop:
	for si := Sym(1); si < Sym(len(l.objSyms)); si++ {
		relocs := l.Relocs(si)
		for ri := 0; ri < relocs.Count(); ri++ {
			r := relocs.At(ri)
			rs := r.Sym()
			if rs != 0 && l.objSyms[rs].objidx == extObj {
				pp := l.payloads[l.objSyms[rs].s]
				if pp != nil && pp.kind == sym.SXREF && pp.name != ".got" {
					result = append(result, rs)
					fromr = append(fromr, si)
					if limit != -1 && len(result) >= limit {
						break outerloop
					}
				}
			}
		}
	}
	return result, fromr
}

// AssignTextSymbolOrder populates the Textp slices within each
// library and compilation unit, insuring that packages are laid down
// in dependency order (internal first, then everything else). Return value
// is a slice of all text syms.
func (l *Loader) AssignTextSymbolOrder(libs []*sym.Library, intlibs []bool, extsyms []Sym) []Sym {

	// Library Textp lists should be empty at this point.
	for _, lib := range libs {
		if len(lib.Textp) != 0 {
			panic("expected empty Textp slice for library")
		}
		if len(lib.DupTextSyms) != 0 {
			panic("expected empty DupTextSyms slice for library")
		}
	}

	// Used to record which dupok symbol we've assigned to a unit.
	// Can't use the onlist attribute here because it will need to
	// clear for the later assignment of the sym.Symbol to a unit.
	// NB: we can convert to using onList once we no longer have to
	// call the regular addToTextp.
	assignedToUnit := MakeBitmap(l.NSym() + 1)

	// Start off textp with reachable external syms.
	textp := []Sym{}
	for _, sym := range extsyms {
		if !l.attrReachable.Has(sym) {
			continue
		}
		textp = append(textp, sym)
	}

	// Walk through all text symbols from Go object files and append
	// them to their corresponding library's textp list.
	for _, r := range l.objs[goObjStart:] {
		lib := r.unit.Lib
		for i, n := uint32(0), uint32(r.NAlldef()); i < n; i++ {
			gi := l.toGlobal(r, i)
			if !l.attrReachable.Has(gi) {
				continue
			}
			osym := r.Sym(i)
			st := sym.AbiSymKindToSymKind[objabi.SymKind(osym.Type())]
			if !st.IsText() {
				continue
			}
			dupok := osym.Dupok()
			if r2, i2 := l.toLocal(gi); r2 != r || i2 != i {
				// A dupok text symbol is resolved to another package.
				// We still need to record its presence in the current
				// package, as the trampoline pass expects packages
				// are laid out in dependency order.
				lib.DupTextSyms = append(lib.DupTextSyms, gi)
				continue // symbol in different object
			}
			if dupok {
				lib.DupTextSyms = append(lib.DupTextSyms, gi)
				continue
			}

			lib.Textp = append(lib.Textp, gi)
		}
	}

	// Now assemble global textp, and assign text symbols to units.
	for _, doInternal := range [2]bool{true, false} {
		for idx, lib := range libs {
			if intlibs[idx] != doInternal {
				continue
			}
			lists := [2][]sym.LoaderSym{lib.Textp, lib.DupTextSyms}
			for i, list := range lists {
				for _, s := range list {
					sym := s
					if !assignedToUnit.Has(sym) {
						textp = append(textp, sym)
						unit := l.SymUnit(sym)
						if unit != nil {
							unit.Textp = append(unit.Textp, s)
							assignedToUnit.Set(sym)
						}
						// Dupok symbols may be defined in multiple packages; the
						// associated package for a dupok sym is chosen sort of
						// arbitrarily (the first containing package that the linker
						// loads). Canonicalizes its Pkg to the package with which
						// it will be laid down in text.
						if i == 1 /* DupTextSyms2 */ && l.SymPkg(sym) != lib.Pkg {
							l.SetSymPkg(sym, lib.Pkg)
						}
					}
				}
			}
			lib.Textp = nil
			lib.DupTextSyms = nil
		}
	}

	return textp
}

// ErrorReporter is a helper class for reporting errors.
type ErrorReporter struct {
	ldr              *Loader
	AfterErrorAction func()
}

// Errorf method logs an error message.
//
// After each error, the error actions function will be invoked; this
// will either terminate the link immediately (if -h option given)
// or it will keep a count and exit if more than 20 errors have been printed.
//
// Logging an error means that on exit cmd/link will delete any
// output file and return a non-zero error code.
func (reporter *ErrorReporter) Errorf(s Sym, format string, args ...any) {
	if s != 0 && reporter.ldr.SymName(s) != "" {
		// Note: Replace is needed here because symbol names might have % in them,
		// due to the use of LinkString for names of instantiating types.
		format = strings.ReplaceAll(reporter.ldr.SymName(s), "%", "%%") + ": " + format
	} else {
		format = fmt.Sprintf("sym %d: %s", s, format)
	}
	format += "\n"
	fmt.Fprintf(os.Stderr, format, args...)
	reporter.AfterErrorAction()
}

// GetErrorReporter returns the loader's associated error reporter.
func (l *Loader) GetErrorReporter() *ErrorReporter {
	return l.errorReporter
}

// Errorf method logs an error message. See ErrorReporter.Errorf for details.
func (l *Loader) Errorf(s Sym, format string, args ...any) {
	l.errorReporter.Errorf(s, format, args...)
}

// Symbol statistics.
func (l *Loader) Stat() string {
	s := fmt.Sprintf("%d symbols, %d reachable\n", l.NSym(), l.NReachableSym())
	s += fmt.Sprintf("\t%d package symbols, %d hashed symbols, %d non-package symbols, %d external symbols\n",
		l.npkgsyms, l.nhashedsyms, int(l.extStart)-l.npkgsyms-l.nhashedsyms, l.NSym()-int(l.extStart))
	return s
}

// For debugging.
func (l *Loader) Dump() {
	fmt.Println("objs")
	for _, r := range l.objs[goObjStart:] {
		if r != nil {
			fmt.Println(r.unit.Lib)
		}
	}
	fmt.Println("extStart:", l.extStart)
	fmt.Println("Nsyms:", len(l.objSyms))
	fmt.Println("syms")
	for i := Sym(1); i < Sym(len(l.objSyms)); i++ {
		pi := ""
		if l.IsExternal(i) {
			pi = fmt.Sprintf("<ext %d>", l.extIndex(i))
		}
		sect := ""
		if l.SymSect(i) != nil {
			sect = l.SymSect(i).Name
		}
		fmt.Printf("%v %v %v %v %x %v\n", i, l.SymName(i), l.SymType(i), pi, l.SymValue(i), sect)
	}
	fmt.Println("symsByName")
	for sh := 0; sh < nNameShards; sh++ {
		for name, i := range l.symsByName[0][sh] {
			fmt.Println(i, name, 0)
		}
		for name, i := range l.symsByName[1][sh] {
			fmt.Println(i, name, 1)
		}
	}
	fmt.Println("payloads:")
	for i := range l.payloads {
		pp := l.payloads[i]
		fmt.Println(i, pp.name, pp.ver, pp.kind)
	}
}

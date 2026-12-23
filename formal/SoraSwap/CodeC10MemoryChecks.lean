/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Directory

/-! Public CS1 formats and synthetic call frames. The miniature CNTR below
exercises the callable field only. It is not a deployable image. -/
namespace SoraSwap.CodeC10MemoryChecks
open NoritoChecksum (Bytes little)
open CodeRouteRecord (sized vector)
open CodeC10Header (Header)
open CodeC10Schema (measure forest)
open CodeC10Directory (row rows directory lookup descriptor frame)
open CodeC10ControlStep (Bank read)
open CodeC10FrameAccess (Frame root child)
open CodeC10Region (Store table)
open CodeC10WordMemory (store deposit restore effective applyStore valid)
open CodeC10MemoryPort (Space single fetch write writes push pop)

private def header (xs : Bytes) : Header :=
  ⟨xs.length,xs.foldr (fun b n => b.toNat + 256 * n) 0⟩

private def cs (count : Nat) (nodes : Bytes) : Bytes :=
  [0x43,0x53,0x31,0] ++ little 8 count ++ nodes

private def record (pc size : Nat) (args results : Bytes) : Bytes :=
  sized (little 8 pc) ++ sized (little 4 size) ++ sized args ++ sized results

private def emptyArgs := cs 0 []
private def unitResult := cs 1 [6]
private def pair := cs 3 [1,2,0,0,0,5,2,5,2]

example :
    measure (header emptyArgs) = some [] ∧ measure (header unitResult) = some [1] ∧
    measure (header (cs 3 [5,0,5,7,5,13])) = some [1,1,1] ∧
    measure (header pair) = some [2] ∧
    measure (header (cs 2 [4,4,5,0])) = some [1] := by
  decide +kernel

-- A DLMM plan returns two quantities and one handle for a list of
-- four-word products. Its nine nodes occupy three result slots.
private def plan := cs 9 [1,3,0,0,0,5,2,5,2,4,64,1,4,0,0,0,5,0,5,2,5,2,5,2]

example :
    measure (header plan) = some [3] ∧
    row (header (record 28536 368 (cs 4 [5,2,5,2,5,0,5,0]) plan)) =
      some ⟨7134,368,4,3⟩ := by
  decide +kernel

-- The field names and leaf kinds follow contracts/dlmm/dlmm_pool.ko.
-- Spell out each compact string and field width independently of the parser.
private def position (first : String) := cs 8 (
  [0,18] ++ "DlmmPool::Position".toUTF8.data.toList ++ [7,0,0,0,0,0,0,0] ++
  [6,5] ++ first.toUTF8.data.toList ++ [4,3] ++ "bin".toUTF8.data.toList ++
  [7,6] ++ "shares".toUTF8.data.toList ++
  [10,9] ++ "debt_base".toUTF8.data.toList ++ [11,10] ++ "debt_quote".toUTF8.data.toList ++
  [12,11] ++ "credit_base".toUTF8.data.toList ++ [13,12] ++ "credit_quote".toUTF8.data.toList ++
  [5,7,5,0,5,2,5,1,5,1,5,2,5,2])

example :
    (position "owner").length = 124 ∧
    forest (header (position "owner")) = some [.product 7,.leaf 7,.leaf 0,.leaf 2,
      .leaf 1,.leaf 1,.leaf 2,.leaf 2] ∧
    row (header (record 11836 16 (cs 2 [5,7,5,0]) (position "owner"))) =
      some ⟨2959,16,2,7⟩ ∧
    row (header (record 26632 128 (position "owner") (position "owner"))) =
      some ⟨6658,128,7,7⟩ ∧
    measure (header (position "other")) = none := by
  decide +kernel

example :
    measure (header ([0x43,0x53,0x32,0] ++ little 8 1 ++ [6])) = none ∧
    measure (header (cs 1 [6,6])) = none ∧ measure (header (cs 2 [6])) = none ∧
    measure (header (cs 1 [5])) = none ∧ measure (header (cs 1 [5,14])) = none ∧
    measure (header (cs 1 [7])) = none ∧ measure (header (cs 1 [4,1])) = none ∧
    measure (header (cs 2 [4,0,6])) = none ∧ measure (header (cs 2 [4,65,6])) = none ∧
    measure (header (cs 2 [1,1,0,0,0,6])) = none ∧
    measure (header (cs 2 [1,2,0,0,0,6])) = none := by
  decide +kernel

private def outerRow := record 4 64 emptyArgs unitResult
private def innerRow := record 12 32 (cs 1 [5,2]) pair
private def file (field : Bytes) : CodeC10Image.File :=
  let body := header ((List.replicate 9 [1,0]).flatten ++ sized field)
  let offset := 96 + body.size
  ⟨"test",offset+16,(body.size <<< (8*79)) + (body.raw <<< (8*96)),offset⟩

private def image := file (vector [outerRow,innerRow])

example :
    directory image = some [⟨1,64,0,1⟩,⟨3,32,1,2⟩] ∧
    lookup image 3 = some ⟨3,32,1,2⟩ ∧ lookup image 12 = none ∧
    directory (file (little 8 2 ++ sized outerRow)) = none ∧
    rows 1 (header (sized outerRow ++ sized innerRow)) = none ∧
    row (header (innerRow ++ [0])) = none ∧
    row (header (record 5 64 emptyArgs unitResult)) = none ∧
    row (header (record 4 24 emptyArgs unitResult)) = none ∧
    row (header (record 4 4194320 emptyArgs unitResult)) = none ∧
    row (header (record 4 64 emptyArgs emptyArgs)) = none ∧
    row (header (record 4 64 emptyArgs (cs 2 [5,1,5,2]))) = none := by
  decide +kernel

private def top := 0x310000
private def base := top - 64
private def out := base + 16
private def regs (sp a n r k : Nat) : Bank := fun i => BitVec.ofNat 64 (match i with
  | 31 => sp
  | 10 => a
  | 11 => n
  | 12 => r
  | 13 => k
  | _ => 0)

private def parent : Frame := ⟨⟨base,top⟩,⟨0,0⟩,⟨0x100000,0x100008⟩,1⟩
private def helper : Frame := ⟨⟨base-32,base⟩,⟨base,base+8⟩,⟨out,out+16⟩,2⟩
private def live := regs base base 1 out 2
private def returning := regs base out 2 0 0

example :
    descriptor image 1 (regs top 0 0 0x100000 1) = some parent ∧
    descriptor image 3 live = some helper ∧
    descriptor image 2 live = none ∧ descriptor image 3 (regs base base 0 out 2) = none ∧
    descriptor image 3 (regs base base 1 out 1) = none ∧
    descriptor image 3 (regs base base 1 (out+1) 2) = none ∧
    descriptor image 1 (regs top 8 0 0x100000 1) = none ∧
    frame ⟨3,32,1,2⟩ (regs 16 base 1 out 2) = none ∧
    table 8 8192 = some ⟨8,65544⟩ ∧ table 8 8193 = none ∧ table (2^64-8) 1 = none := by
  decide +kernel

private def init : Space := ⟨[CodeC10MemoryView.fresh parent],fun _ => 0xa5⟩
private def value : CodeC10BytePC.Word := 0x8899aabbccddeeff
private def before : Bank := fun i => if i = 5 then value else BitVec.ofNat 64 top
private def arg := deposit before 5 31 (-64)
private def ready := writes init [arg,store out 11,store (out+8) 12,store (top-8) 13]
private def entered := ready.bind fun p => push p helper top

-- Vary the old stack and initial result bytes arbitrarily while keeping
-- ordinary external memory fixed. Neither read port may distinguish them.
private def shadow (hidden : CodeC10Region.Memory) : Space :=
  ⟨init.frames,fun i =>
    if i < CodeC10FrameAccess.floor ∧ ¬CodeC10Region.inside parent.results i
    then init.mem i else hidden i⟩

example (hidden : CodeC10Region.Memory) :
    single init = single (shadow hidden) ∧ fetch init = fetch (shadow hidden) := by
  have same : CodeC10MemoryPort.Same init (shadow hidden) := by
    refine ⟨rfl,CodeC10MemoryView.first ?_ ?_⟩
    · intro i low outside
      simp [shadow,low,outside]
    · intro i inside
      simp [parent,CodeC10Region.inside] at inside
  exact ⟨CodeC10MemoryPort.views same,CodeC10MemoryPort.loads same⟩

example :
    root parent top = true ∧ root parent (top-1) = false ∧
    root {parent with results := ⟨base,base+8⟩} top = false ∧
    child parent helper top [arg] = true ∧
    child parent {helper with stack := ⟨base-48,base-16⟩} top [arg] = false ∧
    child parent {helper with results := ⟨top-8,top+8⟩} top [arg] = false ∧
    child parent {helper with results := ⟨base,base+16⟩} top [arg] = false ∧
    (push init helper top).isSome = false ∧ entered.isSome = true := by
  decide +kernel

-- Read the old base even when it is also the load destination. The
-- address wraps, but a window crossing the end of u64 is invalid.
example :
    effective before 31 (-64) = base ∧ effective before 0 (-8) = 2^64-8 ∧
    effective (fun _ => -1) 2 9 = 8 ∧ valid (2^64-8) = false ∧
    read (restore (applyStore init.mem arg) before 31 31 (-64)) 31 = value ∧
    read (restore (applyStore init.mem arg) before 0 31 (-64)) 0 = 0 ∧
    (ready.bind fun p => single p base) = some 0xff ∧
    (ready.bind fun p => single p (base+7)) = some 0x88 ∧
    (ready.bind fun p => fetch p base) = some value ∧
    (ready.bind fun p => fetch p (base+1)) = none := by
  decide +kernel

private def short : Store := ⟨⟨base,base+7⟩,fun _ => 0x11⟩

example :
    fetch init base = none ∧ single init base = none ∧
    ((write init short).bind fun p => single p (base+6)) = some 0x11 ∧
    ((write init short).bind fun p => single p (base+7)) = none ∧
    ((write init short).bind fun p => fetch p base) = none ∧
    ((write init short).bind fun p => push p helper top).isSome = false ∧
    (write init ⟨⟨top-1,top+1⟩,fun _ => 1⟩).isSome = false ∧
    (write init ⟨⟨base+2,base⟩,fun _ => 1⟩).isSome = false := by
  decide +kernel

-- Both result slots were already written by the parent. A fresh child
-- must initialize both anew and cannot read its own borrowed output.
private def first := entered.bind fun p => write p (store out value)
private def done := first.bind fun p => write p (store (out+8) 42)
private def back := done.bind fun p => pop p returning

example :
    (entered.bind fun p => fetch p base) = some value ∧
    (entered.bind fun p => write p (store base 0)).isSome = false ∧
    (entered.bind fun p => fetch p (top-8)) = none ∧
    (entered.bind fun p => fetch p out) = none ∧
    (first.bind fun p => pop p returning).isSome = false ∧
    (done.bind fun p => fetch p out) = none ∧ (done.bind fun p => single p out) = none := by
  decide +kernel

example :
    (done.bind fun p => pop p (regs (base-8) out 2 0 0)).isSome = false ∧
    (done.bind fun p => pop p (regs base (out+8) 2 0 0)).isSome = false ∧
    (done.bind fun p => pop p (regs base out 1 0 0)).isSome = false ∧
    (back.bind fun p => fetch p out) = some value ∧
    (back.bind fun p => fetch p (out+8)) = some 42 ∧
    (back.bind fun p => fetch p (top-8)) = some 13 ∧
    (back.bind fun p => pop p returning).isSome = false := by
  decide +kernel

-- With an initially empty result buffer, returning marks precisely the
-- two delivered slots as readable. The neighbouring words remain hidden.
private def handoff : Option Space := do
  let p ← write init arg
  let q ← push p helper top
  let r ← writes q [store out value,store (out+8) 42]
  pop r returning

example :
    ((write init arg).bind fun p => fetch p out) = none ∧
    (handoff.bind fun p => fetch p out) = some value ∧
    (handoff.bind fun p => fetch p (out+8)) = some 42 ∧
    (handoff.bind fun p => single p (out-1)) = none ∧
    (handoff.bind fun p => single p (out+16)) = none := by
  decide +kernel

end SoraSwap.CodeC10MemoryChecks

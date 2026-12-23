/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildCapture

/-! Materialize the captured pointer atoms in a separate VM. A final
Boolean occupies a word but has no TLV allocation. The child may relocate
the pointers independently of their original addresses and aliases. -/
namespace SoraSwap.CodeC10ChildInstall
open CodeC10ChildCapture (Tape Typed suffix)
open CodeC10ChildSchema (Spec)
open CodeC10ArgumentHeap (Cursor Output Valid Owned Contains Split scatter packed)
open CodeC10ArgumentStart (room results bank start memory)
open CodeC10Region (Memory)
open CodeC10BytePC (Word)
open CodeC10ControlStep (Bank)
open CodeC10ArgumentWords (read roundtrip atIndex)
open CodeC10WordMemory (load)

def appendFlag (out : Output) (flag : Option Bool) : Output :=
  {out with words := out.words ++ suffix flag}

def install (c : Cursor) (m : Memory) (t : Tape) (count : Nat) : Option Output := do
  guard (Valid c)
  let out ← scatter c m t.rows
  let o := appendFlag out t.flag
  guard (room o count)
  return o

variable {c : Cursor} {m : Memory} {t : Tape} {o : Output} {count i : Nat}
  {s : Spec} {x : NumericScalar.Scalar}

theorem accepted : install c m t count = some o ↔
    Valid c ∧ ∃ out, scatter c m t.rows = some out ∧ appendFlag out t.flag = o ∧ room o count := by
  simp only [install,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard]
  grind

structure Placed (c : Cursor) (m : Memory) (t : Tape) (count : Nat) (o : Output) : Prop where
  valid : Valid o.cursor
  fits : room o count
  length : o.words.length = t.rows.length + (suffix t.flag).length
  previous : ∀ i, Owned c i → Owned o.cursor i ∧ memory o i = m i
  apart : Split o.words t.rows
  point : ∀ (i : Nat) x, t.numbers[i]? = some x →
    ∃ w, o.words[i]? = some w ∧ Contains c o.cursor (memory o) w (NumericFrame.envelope x)
  inline : ∀ w ∈ suffix t.flag, o.words[t.numbers.length]? = some w

theorem placed (ok : install c m t count = some o) : Placed c m t count o := by
  obtain ⟨valid,out,go,rfl,fits⟩ := accepted.mp ok
  have p := packed valid go
  have len : out.words.length = t.numbers.length := by simpa [Tape.rows] using p.count
  refine ⟨p.valid,fits,by simp [appendFlag,p.count],?_,?_,?_,?_⟩
  · intro i h
    obtain ⟨owned,same⟩ := p.previous i h
    exact ⟨owned,(CodeC10ArgumentStart.retained fits owned).trans same⟩
  · intro i j x y u v lt xi yj ui vj
    have small := (List.getElem?_eq_some_iff.mp yj).1
    simp only [appendFlag,List.getElem?_append_left (show j < out.words.length by rwa [p.count]),
      List.getElem?_append_left (show i < out.words.length by rw [p.count]; omega)] at ui vj
    exact p.apart i j x y u v lt xi yj ui vj
  · intro i x hit
    have row : t.rows[i]? = some (NumericFrame.envelope x) := by simp [Tape.rows,hit]
    obtain ⟨w,pos,align,addr,bound,sz,block⟩ := p.copied i _ row
    have lt := (List.getElem?_eq_some_iff.mp pos).1
    refine ⟨w,by simp only [appendFlag,List.getElem?_append_left lt,pos],align,addr,bound,sz,?_⟩
    intro j h
    obtain ⟨owned,new,eq⟩ := block j h
    exact ⟨owned,new,(CodeC10ArgumentStart.retained fits owned).trans eq⟩
  · intro w mem
    simp only [appendFlag,← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    cases h : t.flag <;> simp [h,suffix] at mem ⊢
    exact mem.symm

def restored (b : Bank) (m : Memory) (i : Nat) := do
  let w := load m ((b 10).toNat+8*i)
  let raw ← CodeC10ArgumentBytes.envelope m w.toNat
  NumericFrame.parse raw

theorem Placed.words (p : Placed c m t count o) (b : Bank) :
    read (memory o) ((bank o count b) 10).toNat ((bank o count b) 11).toNat = o.words := by
  obtain ⟨a,n,_⟩ := CodeC10ArgumentStart.registers p.fits p.valid b
  rw [a,n]
  exact roundtrip ..

theorem Placed.restored (p : Placed c m t count o) (valid : NumericScalar.Valid x)
    (hit : t.numbers[i]? = some x) (b : Bank) :
    CodeC10ChildInstall.restored (bank o count b) (memory o) i = some x := by
  obtain ⟨w,pos,_,_,_,_,block⟩ := p.point i x hit
  have bytes : CodeC10ArgumentBytes.slice (memory o) w.toNat (NumericFrame.envelope x).length =
      NumericFrame.envelope x := by
    apply List.ext_getElem (CodeC10ArgumentBytes.length ..)
    intro j left right
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem left,CodeC10ArgumentBytes.atIndex _ _ right]
    rw [(block j right).2.2]
  have parsed : PointerEnvelope.parse (NumericFrame.envelope x) = some (NumericFrame.tag x.kind,NumericFrame.frame x) :=
    PointerEnvelope.exact.mpr ⟨NumericFrame.fits valid,rfl⟩
  have bound := (NumericFrame.bounds valid).2.2.1
  have available := CodeC10ArgumentBytes.accepted parsed (by omega) bytes
  have scanned : NumericFrame.parse (NumericFrame.envelope x) = some x := NumericFrame.exact.mpr ⟨valid,rfl⟩
  simp only [CodeC10ChildInstall.restored,CodeC10ArgumentWords.readAt (p.words b) pos,available,
    Option.bind_eq_bind,Option.bind_some,scanned]

theorem available (typed : Typed s t) (valid : Valid c)
    (cnt : 0 < count ∧ count ≤ 8192) (len : s.width ≤ 8192)
    (enough : c.heap + 336*t.rows.length + 8*s.width + 8*count ≤ 0x200000) (m : Memory) :
    ∃ o, install c m t count = some o := by
  have bounded : ∀ row ∈ t.rows, 0 < row.length ∧ row.length ≤ 336 := by
    intro row hit
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hit
    have lim := (NumericFrame.bounds (typed.valid x h)).2.2.1
    have size := NumericFrame.length x
    omega
  obtain ⟨out,go,lim⟩ := CodeC10ArgumentHeap.capacity valid bounded (by omega) m
  refine ⟨_,accepted.mpr ⟨valid,out,go,rfl,?_⟩⟩
  simp only [room,results,appendFlag,List.length_append,(packed valid go).count,typed.width]
  omega

theorem fresh (typed : Typed s t) (cnt : 0 < count ∧ count ≤ 8192)
    (short : s.width ≤ 4) (m : Memory) :
    ∃ o, install CodeC10ArgumentHeap.fresh m t count = some o := by
  apply available typed (by decide) cnt (by omega)
  have := typed.width
  simp only [CodeC10ArgumentHeap.fresh]
  omega

end SoraSwap.CodeC10ChildInstall

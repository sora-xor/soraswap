/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubHistory
import SoraSwap.CodeC10OwnerTree

/-! Successful program-load byte projection for a reused C10 VM. The
old heap is cleared, the code region is overlaid, the old code tail
is zeroed, and OUTPUT is reset. No memory or register fields of the
incoming Seed are trusted. A later load refusal yields no seed. -/
namespace SoraSwap.CodeC10ScrubInstall
open CodeC10ScrubState (Image clean Done done)
open CodeC10ScrubIsolation (Same Reused reuse)
open CodeC10ArgumentBrowser (Seed)
open CodeC10OwnerTree (Policy)
open CodeC10Region (Memory)
open CodeC10Bitmap (Byte)
open CodeC10ScrubRanges (Covered)
open CodeC10ScrubRegisters (secret)
open CodeC10Guest (prepare top)
open CodeC10Image (File)

def length (f : File) := f.size - 48

def code (f : File) (i : Nat) : Byte := BitVec.ofNat 8 (CodeHeader.part f.raw (48+i) 1)

def heap (m : Memory) : Memory := fun i => if 0x100000 ≤ i ∧ i < 0x200000 then 0 else m i

def overlay (f : File) (old : Nat) (m : Memory) : Memory := fun i =>
  if i < length f then code f i else if i < old then 0 else m i

def stage (e : Seed) (old : Nat) (v : Reused) : Seed :=
  {e with regs := prepare e.ctx.gas v.bank
          mem := CodeC10OwnerReset.reset (overlay e.ctx.image.file old (heap v.bytes))}

def Fits (p : Policy) (s : Image) (e : Seed) :=
  48 ≤ e.ctx.image.file.size ∧ length e.ctx.image.file ≤ 0x100000 ∧
    top e.ctx.gas = s.layout.top ∧ (p e.source.name).heap = s.layout.heap

instance (p : Policy) (s : Image) (e : Seed) : Decidable (Fits p s e) := by
  unfold Fits
  infer_instance

/-- finish is a supplied verdict for separate program-install checks.
No failure after scrubbing produces a reusable program. -/
def load (p : Policy) (s : Image) (e : Seed) (finish : Bool) : Option Seed := do
  guard (Fits p s e)
  let t ← clean s
  guard finish
  return stage e s.layout.code (reuse t)

variable {p : Policy} {s t : Image} {e a : Seed} {finish : Bool} {i : Nat}

theorem loaded :
    load p s e finish = some a ↔ Fits p s e ∧ finish ∧
      ∃ u, clean s = some u ∧ a = stage e s.layout.code (reuse u) := by
  simp only [load,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  constructor
  · rintro ⟨_,ready,u,go,_,ok,rfl⟩
    simp [guard] at ready ok
    exact ⟨ready,ok,u,go,rfl⟩
  · rintro ⟨ready,ok,u,go,rfl⟩
    exact ⟨(),by simp [guard,ready],u,go,(),by simp [guard,ok],rfl⟩

theorem refused (fail : ¬CodeC10ScrubState.Admitted s ∨ ¬Fits p s e ∨ finish = false) :
    load p s e finish = none := by
  cases go : load p s e finish with
  | none => rfl
  | some a =>
    obtain ⟨fit,ok,u,done,_⟩ := loaded.mp go
    have yes := CodeC10ScrubState.admitted.mp ⟨u,done⟩
    simp [fit,ok,yes] at fail

theorem isolated (h : Same s t) :
    load p s e finish = load p t e finish := by
  have agree := CodeC10ScrubIsolation.isolated h
  have fits : Fits p s e ↔ Fits p t e := by simp only [Fits,h.layout]
  simp only [load,bind,guard,pure,h.layout,fits]
  by_cases ok : Fits p t e
  · rw [ite_eq_left ok]
    cases finish with
    | false =>
      cases left : clean s <;> cases right : clean t <;> rfl
    | true =>
      cases first : clean s <;> cases second : clean t <;>
        simp [first,second] at agree ⊢ <;> rw [agree]
  · rw [ite_eq_right ok]
    rfl

structure Installed (s : Image) (e a : Seed) : Prop where
  origin : a.source = e.source ∧ a.ctx = e.ctx ∧ a.root = e.root ∧ a.steps = e.steps ∧
    a.cursor = e.cursor
  cleanup : ∃ t, clean s = some t ∧ Done s t ∧ a = stage e s.layout.code (reuse t)
  program : ∀ i, i < length e.ctx.image.file → a.mem i = code e.ctx.image.file i
  tail : ∀ i, length e.ctx.image.file ≤ i → i < s.layout.code → a.mem i = 0
  emptyHeap : ∀ i, 0x100000 ≤ i → i < 0x200000 → a.mem i = 0
  input : ∀ i, 0x200000 ≤ i → i < 0x210000 → a.mem i = s.mem i
  output : CodeC10OwnerOutput.Cleared a.mem
  erased : ∀ i, Covered s.labels i → a.mem i = 0
  publicStack : ∀ i, 0x300000 ≤ i → ¬Covered s.labels i → a.mem i = s.mem i
  pointer : a.regs 31 = BitVec.ofNat 64 (top e.ctx.gas)
  zero : ∀ i, i ≠ 31 → secret s.regs i → a.regs i = 0
  ordinary : ∀ i, i ≠ 31 → ¬secret s.regs i → a.regs i = s.regs.words i

theorem reset (m : Memory) (h : i < 0x210000 ∨ 0x218000 ≤ i) :
    CodeC10OwnerReset.reset m i = m i := by
  have miss : CodeC10Region.inside CodeC10OwnerCursor.output i = false := by
    cases eq : CodeC10Region.inside CodeC10OwnerCursor.output i with
    | false => rfl
    | true =>
      have lower : 0x210000 ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp eq).1
      have upper : i < 0x218000 := of_decide_eq_true (Bool.and_eq_true_iff.mp eq).2
      omega
  simp [CodeC10OwnerReset.reset,miss]

theorem installed (go : load p s e finish = some a) : Installed s e a := by
  obtain ⟨⟨_,cap,_,_⟩,_,u,cleared,rfl⟩ := loaded.mp go
  have post := done cleared
  obtain ⟨ok,all,_⟩ := CodeC10ScrubState.cleaned.mp cleared
  have before := ok.1.code
  have size := ok.1.heap
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨u,cleared,post,rfl⟩,?_,?_,?_,?_,
    CodeC10OwnerReset.cleared _,?_,?_,rfl,?_,?_⟩
  · intro i hi
    rw [stage]
    dsimp only
    rw [reset _ (by omega),overlay,ite_eq_left hi]
  · intro i lo hi
    dsimp only [stage]
    rw [reset _ (by omega),overlay,ite_eq_right (by omega),ite_eq_left hi]
  · intro i lo hi
    dsimp only [stage]
    rw [reset _ (by omega),overlay,ite_eq_right (by omega),ite_eq_right (by omega),
      heap,ite_eq_left ⟨lo,hi⟩]
  · intro i lo hi
    dsimp only [stage,reuse]
    rw [reset _ (by omega),overlay,ite_eq_right (by omega),ite_eq_right (by omega),
      heap,ite_eq_right (by omega),CodeC10ScrubState.unchanged cleared i (by omega)]
  · intro i hit
    have loc := CodeC10ScrubWalk.location ok.2.2.2.2
      ((CodeC10ScrubWalk.validated ok.2.2.2.2).mpr all) hit
    dsimp only [stage,reuse]
    rw [reset _ (by omega),overlay,ite_eq_right (by omega),ite_eq_right (by omega),heap,post.erased _ hit]
    simp
  · intro i lower visible
    dsimp only [stage,reuse]
    rw [reset _ (by omega),overlay,ite_eq_right (by omega),ite_eq_right (by omega),
      heap,ite_eq_right (by omega),post.publicByte _ visible]
  · intro i ne hit
    simp [stage,reuse,prepare,CodeC10WordMemory.put,ne,post.registers i hit]
  · intro i ne miss
    simp [stage,reuse,prepare,CodeC10WordMemory.put,ne,post.publicWord i miss]

end SoraSwap.CodeC10ScrubInstall

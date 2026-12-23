/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputSelector

/-! Reserved GET_PRIVATE_INPUT in an admitted execution context. Separate
the pre-debit gate, the selected record, and the exact heap reservation.
The meter models the fixed quote on success and ordinary unmetered
host errors. Native recorder admission and the frame checks on the
actual store remain external. -/
namespace SoraSwap.CodeC10InputHost
open CodeC10ScrubState (Image)
open CodeC10InputTransport (Packet Bounded width read Alike)
open CodeC10InputSelector (index nominal clear Safe Access admissible)
open CodeC10ArgumentHeap (align)
open CodeC10Region (Store Memory)
open NumericScalar (Scalar Valid)
open CodeC10TagStage (Stage Pair)
open CodeC10InputRecord (encode tag)

def cost := 2048

def payload (x : Scalar) : Memory :=
  fun i => ((NumericFrame.envelope x)[i]?.getD 0).toBitVec

def block (u : Nat) (x : Scalar) : Store :=
  ⟨⟨0x100000 + u,0x100000 + u + width x⟩,payload x⟩

def next (u : Nat) (x : Scalar) := u + align (width x)

structure Grant where
  value : Scalar
  write : Store
  cursor : Nat

def allocate (u limit : Nat) (x : Scalar) : Option Grant :=
  if next u x ≤ limit then some ⟨x,block u x,next u x⟩ else none

def fetch (rs : Packet) (s : Image) (u : Nat) :=
  (read rs (index s) (nominal s)).bind (allocate u s.layout.heap)

/-- First component is the gas left at the host return. The guest may
only publish a grant after its private range reservation also succeeds. -/
def reserve (rs : Packet) (s : Image) (u gas : Nat) (frame : Access) : Nat × Option Grant :=
  if admissible s frame && decide (cost ≤ gas) then (gas-cost,fetch rs s u) else (gas,none)

/-- Projection used to replay successful input operations. It can ignore
frame probes only because valid small selectors cannot hit a private byte. -/
def issue (rs : Packet) (s : Image) (u gas : Nat) :=
  if clear s && decide (cost ≤ gas) then fetch rs s u else none

structure Requested (rs : Packet) (s : Image) (u gas : Nat) (g : Grant) : Prop where
  publicRegs : clear s
  funds : cost ≤ gas
  atIndex : rs[index s]? = some (encode g.value)
  expected : nominal s = tag g.value.kind
  valid : Valid g.value
  bytes : g.write = block u g.value
  cursor : g.cursor = next u g.value
  fits : g.cursor ≤ s.layout.heap

variable {s : Image} {rs ts : Packet} {u gas left : Nat} {g h : Grant} {frame : Access}
    {x y : Scalar} {p q : Stage}

theorem requested : issue rs s u gas = some g ↔ Requested rs s u gas g := by
  constructor
  · unfold issue
    split
    · rename_i ok
      obtain ⟨off,budget⟩ := Bool.and_eq_true_iff.mp ok
      intro go
      obtain ⟨v,read,act⟩ := Option.bind_eq_some_iff.mp go
      obtain ⟨idx,kind,valid⟩ := CodeC10InputTransport.selected.mp read
      unfold allocate at act
      split at act
      · cases Option.some.inj act
        exact ⟨off,of_decide_eq_true budget,idx,kind,valid,rfl,rfl,by assumption⟩
      · contradiction
    · simp
  · intro ok
    have pass : read rs (index s) (nominal s) = some g.value :=
      CodeC10InputTransport.selected.mpr ⟨ok.atIndex,ok.expected,ok.valid⟩
    simp only [issue,ok.publicRegs,ok.funds,decide_true,Bool.and_self,ite_true,fetch,pass,
      Option.bind_some,allocate,ok.fits,← ok.bytes,← ok.cursor]

theorem projected (h : Safe s) (mode : s.zk) (bound : Bounded rs) :
    (reserve rs s u gas frame).2 = issue rs s u gas := by
  cases got : read rs (index s) (nominal s) with
  | none =>
    unfold reserve issue fetch
    rw [got,Option.bind_none]
    split <;> split <;> rfl
  | some x =>
    rw [reserve,CodeC10InputSelector.approved h mode bound got,issue]
    split <;> rfl

theorem charged (go : reserve rs s u gas frame = (left,some g)) :
    admissible s frame ∧ cost ≤ gas ∧ left + cost = gas ∧ fetch rs s u = some g := by
  unfold reserve at go
  split at go
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    cases Prod.mk.inj go with
    | intro a b => exact ⟨ok.1,ok.2,by omega,b⟩
  · simp at go

theorem metered (h : Safe s) (mode : s.zk) (bound : Bounded rs) :
    reserve rs s u gas frame = (left,some g) ↔
      Requested rs s u gas g ∧ left + cost = gas := by
  constructor
  · intro go
    refine ⟨requested.mp ?_,(charged go).2.2.1⟩
    rw [← projected (frame := frame) h mode bound,go]
  · rintro ⟨ok,amount⟩
    have pass := (projected (u := u) (gas := gas) (frame := frame) h mode bound).trans
      (requested.mpr ok)
    unfold reserve at *
    split at pass
    · rename_i cond
      rw [ite_eq_left cond]
      exact Prod.ext (show gas - cost = left by omega) pass
    · contradiction

theorem insufficient (short : gas < cost) :
    reserve rs s u gas frame = (gas,none) := by simp [reserve,Nat.not_le.mpr short]

theorem uncharged (bad : admissible s frame = false) :
    reserve rs s u gas frame = (gas,none) := by simp [reserve,bad]

theorem refused (ok : admissible s frame) (funds : cost ≤ gas) (miss : fetch rs s u = none) :
    reserve rs s u gas frame = (gas-cost,none) := by simp [reserve,ok,funds,miss]

theorem geometry (ok : Requested rs s u gas g) (space : s.layout.heap ≤ 0x100000) (aligned : u % 8 = 0) :
    g.write.range.start = 0x100000 + u ∧
    g.write.range.stop = g.write.range.start + width g.value ∧
    83 ≤ width g.value ∧ width g.value ≤ 148 ∧ u < g.cursor ∧
    g.cursor % 8 = 0 ∧ g.write.range.stop ≤ 0x100000 + g.cursor ∧
    0x100000 + g.cursor < g.write.range.stop + 8 ∧ g.cursor ≤ 0x100000 := by
  have hi : width g.value ≤ 148 := (NumericFrame.bounds ok.valid).2.2.1
  have lo : 83 ≤ width g.value := by
    rw [width,NumericFrame.length,NumericFrame.body_size]
    omega
  have capacity := ok.fits
  rw [ok.cursor,next,align] at capacity
  simp only [ok.bytes,block,ok.cursor,next,align]
  refine ⟨trivial,trivial,lo,hi,?_,?_,?_,?_,?_⟩ <;> omega

def Equivalent (a b : Grant) := a.write.range = b.write.range ∧ a.cursor = b.cursor

theorem paired (sim : Alike rs ts) (same : Pair p q) :
    Option.Rel Equivalent (issue rs p.vm u gas) (issue ts q.vm u gas) := by
  have eq : clear p.vm = clear q.vm := by rw [clear,clear,same.same.tags]
  rw [issue,issue,← eq]
  split
  · rename_i cond
    obtain ⟨i,k⟩ := CodeC10InputSelector.same same (Bool.and_eq_true_iff.mp cond).1
    simp only [fetch,i,k,same.same.layout]
    have related := CodeC10InputTransport.rel sim (index q.vm) (nominal q.vm)
    generalize read rs (index q.vm) (nominal q.vm) = l,
      read ts (index q.vm) (nominal q.vm) = r at *
    cases related with
    | none => exact .none
    | @some v w len =>
      change width v = width w at len
      simp only [Option.bind_some,allocate,next,len]
      by_cases h : u + align (width w) ≤ q.vm.layout.heap
      · simp only [h,ite_true]
        exact .some ⟨by simp only [block,len],rfl⟩
      · simp only [h,ite_false]
        exact .none
  · exact .none

end SoraSwap.CodeC10InputHost

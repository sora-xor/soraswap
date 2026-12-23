/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubTree

/-! Recover memory and its private intervals from an earlier snapshot
and effective writes, newest first. The remaining image fields, including
the register file and recorder, refer to the instant before cleanup.
Only nonempty writes in the captured heap or stack are accepted. -/
namespace SoraSwap.CodeC10ScrubReplay
open CodeC10ScrubState (Image ValidImage accept accepted clean)
open CodeC10ScrubIsolation (Same)
open CodeC10ScrubHistory (Edit replay apply last latest Visible nonzero)
open CodeC10ScrubRanges (Covered)
open CodeC10ScrubWalk (fits validate validated)
open CodeC10Region (Region)
open CodeC10Bitmap (Byte)

structure Source where
  snapshot : Image
  writes : List Edit

def pattern (e : Edit) := (e.write.range,e.hidden,e.capacity)

def withinBounds (s : Image) (es : List Edit) :=
  accept s && validate s.layout s.size s.labels &&
    es.all (fun e => decide (fits s.layout s.size e.write.range))

def rebuild (a : Source) : Option Image :=
  if withinBounds a.snapshot a.writes then apply a.snapshot a.writes else none

structure Checked (a : Source) (u : Image) : Prop where
  valid : ValidImage a.snapshot
  prior : ∀ r ∈ a.snapshot.labels, fits a.snapshot.layout a.snapshot.size r
  writes : ∀ e ∈ a.writes, fits a.snapshot.layout a.snapshot.size e.write.range
  ran : apply a.snapshot a.writes = some u

structure Alike (a b : Source) : Prop where
  snapshot : Same a.snapshot b.snapshot
  spans : a.writes.map pattern = b.writes.map pattern
  publicValue : ∀ i v, last a.writes i = some (false,v) → last b.writes i = some (false,v)

variable {a b : Source} {u v t : Image} {xs ys : List Edit}

theorem checked : rebuild a = some u ↔ Checked a u := by
  unfold rebuild
  constructor
  · intro h
    split at h
    · rename_i ok
      simp only [withinBounds,Bool.and_eq_true,accepted,List.all_eq_true,decide_eq_true_eq] at ok
      exact ⟨ok.1.1,(validated ok.1.1.2.2.2.2).mp ok.1.2,ok.2,h⟩
    · contradiction
  · intro h
    have ok : withinBounds a.snapshot a.writes := by
      simp only [withinBounds,Bool.and_eq_true,accepted,List.all_eq_true,decide_eq_true_eq]
      exact ⟨⟨h.valid,(validated h.valid.2.2.2.2).mpr h.prior⟩,h.writes⟩
    rw [ite_eq_left ok]
    exact h.ran

theorem visible (ok : Checked a u) (done : clean u = some t)
    (i : Nat) (z : Byte) (nz : z ≠ 0) :
    t.mem i = z ↔ Visible a.snapshot a.writes i z :=
  nonzero ok.valid.2.2.2.2 ok.ran done nz

theorem spans (eq : xs.map pattern = ys.map pattern) (labels : List Region) :
    replay labels xs = replay labels ys ∧
    (∀ s : Image, withinBounds s xs = withinBounds s ys) ∧
    (∀ i, (last xs i).map Prod.fst = (last ys i).map Prod.fst) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
    | cons => simp at eq
  | cons e es ih =>
    cases ys with
    | nil => simp at eq
    | cons f fs =>
      simp only [List.map_cons,List.cons.injEq,pattern,Prod.mk.injEq] at eq
      obtain ⟨run,scope,tags⟩ := ih eq.2
      obtain ⟨range,hide,cap⟩ := eq.1
      refine ⟨?_,?_,?_⟩
      · simp only [replay,run,CodeC10ScrubHistory.edit,range,hide,cap]
      · intro s
        have prev := scope s
        simp only [withinBounds] at prev ⊢
        simp only [List.all_cons,range]
        generalize decide (fits s.layout s.size f.write.range) = bit
        cases bit <;> simp [prev]
      · intro i
        simp only [last,range,hide]
        split
        · rfl
        · exact tags i

theorem same (eq : Alike a b) (left : Checked a u) (right : Checked b v) : Same u v := by
  have l := left.ran
  have r := right.ran
  simp only [apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at l r
  obtain ⟨ls,run,rfl⟩ := l
  obtain ⟨rs,go,rfl⟩ := r
  have h := eq.snapshot
  obtain ⟨labels,_,tags⟩ := spans eq.spans b.snapshot.labels
  have common := run
  rw [h.labels,labels,go] at common
  cases Option.some.inj common
  refine ⟨h.layout,h.size,rfl,h.tags,?_,h.words,h.log⟩
  intro i miss
  have one := latest left.valid.2.2.2.2 run a.snapshot.mem i
  have two := latest right.valid.2.2.2.2 go b.snapshot.mem i
  have tag := tags i
  cases seen : last a.writes i with
  | none =>
    rw [seen,Option.map_none] at tag
    have gone : last b.writes i = none := Option.map_eq_none_iff.mp tag.symm
    rw [seen] at one
    rw [gone] at two
    exact one.2.trans ((h.live i (mt one.1.mpr miss)).trans two.2.symm)
  | some pair =>
    rcases pair with ⟨hidden,z⟩
    rw [seen] at one
    cases hidden with
    | false =>
      rw [eq.publicValue i z seen] at two
      exact one.2.trans two.2.symm
    | true => exact False.elim (miss (one.1.mpr rfl))

theorem rangeCheck (eq : Alike a b) :
    withinBounds a.snapshot a.writes = withinBounds b.snapshot b.writes := by
  rw [(spans eq.spans []).2.1]
  have h := eq.snapshot
  have e : accept a.snapshot = accept b.snapshot :=
    Bool.eq_iff_iff.mpr (by rw [accepted,accepted,CodeC10ScrubIsolation.valid h])
  simp only [withinBounds,e,h.layout,h.labels,h.size]

theorem together (eq : Alike a b) : Option.Rel Same (rebuild a) (rebuild b) := by
  have aligned : (rebuild a).isSome = (rebuild b).isSome := by
    rw [rebuild,rebuild,rangeCheck eq]
    split
    · simp only [apply,eq.snapshot.labels,(spans eq.spans b.snapshot.labels).1]
      cases replay b.snapshot.labels b.writes <;> rfl
    · rfl
  cases left : rebuild a <;> cases right : rebuild b
  · exact .none
  · simp [left,right] at aligned
  · simp [left,right] at aligned
  · exact .some (same eq (checked.mp left) (checked.mp right))

/-- No nonzero stack value reaches a loaded program unless the last
write was public, or the original untagged value was untouched. -/
theorem stack {e out : CodeC10ArgumentBrowser.Seed} (ok : Checked a u)
    (load : CodeC10ScrubInstall.Installed u e out) {i : Nat} (lo : 0x300000 ≤ i)
    {z : Byte} (nz : z ≠ 0) :
    out.mem i = z ↔ Visible a.snapshot a.writes i z := by
  obtain ⟨t,go,done,_⟩ := load.cleanup
  have eq : out.mem i = t.mem i := by
    by_cases hit : Covered u.labels i
    · exact (load.erased i hit).trans (done.erased i hit).symm
    · exact (load.publicStack i lo hit).trans (done.publicByte i hit).symm
  rw [eq,visible ok go i z nz]

end SoraSwap.CodeC10ScrubReplay

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmHistory

/-! A missing asset definition or a refused decimal conversion may stop
the transaction. Neither can replace a successful result with a different
payment, state, error code or return value. -/
namespace SoraSwap.CodeFarmRefusal
open CodeFarmClaim (Host Accurate)
open CodeFarmRuntime
open CodePolicy (Loaded)
open FarmCustody (Venue)
open FarmCalls (Site Snapshot Request)
open FarmProgram (Outcome)
open Staking.Farm (Farm Index Position)

variable {n : Nat} {x : Loaded} {v : Venue n} {s : Snapshot n} {r : Request n}
  {g : Host} {α β : Type}

def Extends (a b : Option α) := ∀ z, a = some z → b = some z

theorem keep (a : Option α) : Extends a a :=
  fun _ eq => eq

theorem stopped (a : Option α) : Extends none a :=
  fun _ eq => nomatch eq

theorem bind {a b : Option α} {u w : α → Option β} (head : Extends a b)
    (next : ∀ z, Extends (u z) (w z)) : Extends (a.bind u) (b.bind w) := by
  intro z eq
  obtain ⟨i,found,tail⟩ := Option.bind_eq_some_iff.mp eq
  exact Option.bind_eq_some_iff.mpr ⟨i,head i found,next i _ tail⟩

theorem continueWith (a : Option α) {u w : α → Option β}
    (next : ∀ z, Extends (u z) (w z)) : Extends (a.bind u) (a.bind w) :=
  bind (keep a) next

def complete (g : Host) : Host := {g with found := true, emissionOK := true, creditOK := true}

theorem slot (h : CodeFarmImage.Checked x) (f : Farm) (height rate total : Nat) (b : Bool) :
    Extends (CodeFarmSlot.run x.file b f height rate total)
      (CodeFarmSlot.run x.file true f height rate total) := by
  unfold CodeFarmSlot.run
  apply continueWith
  intro plan
  cases plan with
  | advance tick =>
    cases tick with
    | emit =>
      simp only [CodeFarmSlot.conversion h]
      cases b
      · exact stopped _
      exact keep _
    | _ => exact keep _
  | _ => exact keep _

theorem checkpoint (h : CodeFarmImage.Checked x) (stored : Bool)
    (i : Index) (total : Nat) (p : Position) (b : Bool) :
    Extends (CodeFarmAccrue.run x.file b stored i total p)
      (CodeFarmAccrue.run x.file true stored i total p) := by
  unfold CodeFarmAccrue.run
  apply continueWith
  intro plan
  cases plan with
  | accrue c =>
    cases c with
    | fractional converted sole =>
      apply continueWith
      intro share
      cases converted with
      | some =>
        simp only [CodeFarmSlot.conversion h]
        cases b
        · exact stopped _
        exact keep _
      | none => exact keep _
    | _ => exact keep _
  | _ => exact keep _

theorem owner {p z : Site n → Option (Outcome n)} (key : String)
    (next : ∀ c, Extends (p c) (z c)) :
    Extends (CodeFarmPayment.owner x.file s r key p) (CodeFarmPayment.owner x.file s r key z) := by
  unfold CodeFarmPayment.owner
  apply continueWith
  intro plan
  cases plan <;> try exact keep _
  rename_i b
  rcases b with _ | (_|_) <;> try exact keep _
  apply continueWith
  exact fun i => next i.2

theorem advanced (h : CodeFarmImage.Checked x) {p z : Farm → Nat → Option (Outcome n)}
    (next : ∀ f q, Extends (p f q) (z f q)) :
    Extends (advance x.file g v s r p) (advance x.file (complete g) v s r z) := by
  unfold advance
  apply bind (slot h _ _ _ _ _)
  rintro (_|⟨f,q⟩)
  · exact keep _
  exact next f q

theorem resized (h : CodeFarmImage.Checked x) (stored deposit : Bool)
    (v : Venue n) (s : Snapshot n) (r : Request n) (f : Farm) (key : String)
    (q : Nat) (c : Site n) (b : Bool) :
    Extends (CodeFarmResize.resize x.file b stored deposit v s r f key q c)
      (CodeFarmResize.resize x.file true stored deposit v s r f key q c) := by
  unfold CodeFarmResize.resize
  exact bind (checkpoint h _ _ _ _ _) (fun _ => keep _)

theorem harvested (h : CodeFarmImage.Checked x) (g : Host) (v : Venue n)
    (s : Snapshot n) (r : Request n) (f : Farm) (key : String) (c : Site n) :
    Extends (CodeFarmClaim.harvest x.file g v s r f key c)
      (CodeFarmClaim.harvest x.file (complete g) v s r f key c) := by
  cases found : g.found with
  | false =>
    rw [CodeFarmClaim.absent h _ _ _ _ _ _ _ found]
    exact stopped _
  | true =>
    unfold CodeFarmClaim.harvest
    apply bind (checkpoint h _ _ _ _ _)
    rintro ⟨_,_⟩
    simp only [CodeFarmClaim.disburse,complete,found]
    exact keep _

theorem extendsCall (h : CodeFarmImage.Checked x) (g : Host) (v : Venue n)
    (s : Snapshot n) (r : Request n) :
    Extends (execute x.file g v s r) (execute x.file (complete g) v s r) := by
  cases act : r.action with
  | syncSlot =>
    simp only [execute,act,sync,CodeFarmDecode.decoded h,CodeFarmSelect.select,CodeFarmDecode.expected,
      Option.bind_eq_bind,Option.bind_some]
    apply advanced h
    exact fun _ _ => keep _
  | fundRewards q =>
    simp only [execute,act,fund,CodeFarmDecode.decoded h,CodeFarmSelect.select,CodeFarmDecode.expected,
      Option.bind_eq_bind,Option.bind_some]
    split
    · exact keep _
    apply advanced h
    exact fun _ _ => keep _
  | stake k q =>
    by_cases zero : q = 0
    · simp only [execute,act,stake,CodeFarmDecode.decoded h,CodeFarmSelect.select,zero,
        CodeFarmDecode.expected,ite_true,Option.bind_eq_bind,Option.bind_some]
      exact keep _
    simp only [execute,act,stake,CodeFarmDecode.decoded h,CodeFarmSelect.select,zero,
      CodeFarmDecode.expected,ite_false,Option.bind_eq_bind,Option.bind_some]
    apply advanced h
    intro f _
    split
    · exact resized h _ _ _ _ _ _ _ _ _ _
    apply owner
    exact fun _ => resized h _ _ _ _ _ _ _ _ _ _
  | unstake k q =>
    simp only [execute,act,unstake]
    apply owner
    intro c
    by_cases zero : q = 0
    · simp only [CodeFarmDecode.decoded h,CodeFarmSelect.select,zero,CodeFarmDecode.expected,
        ite_true,Option.bind_eq_bind,Option.bind_some]
      exact keep _
    simp only [CodeFarmDecode.decoded h,CodeFarmSelect.select,zero,CodeFarmDecode.expected,
      ite_false,Option.bind_eq_bind,Option.bind_some]
    apply advanced h
    intro f _
    split
    · exact resized h _ _ _ _ _ _ _ _ _ _
    exact keep _
  | claim k =>
    simp only [execute,act,claim]
    apply owner
    intro c
    apply advanced h
    exact fun _ _ => harvested h _ _ _ _ _ _ _

theorem returned (h : CodeFarmImage.Checked x) (a : Accurate (complete g) v)
    {out : Outcome n} (result : execute x.file g v s r = some out) :
    FarmProgram.invoke v s r = out := by
  have eq := extendsCall h _ _ _ _ _ result
  rw [CodeFarmCommit.exactCall h a] at eq
  exact Option.some.inj eq

theorem committed (h : CodeFarmImage.Checked x) (a : Accurate (complete g) v)
    (s : Snapshot n) (r : Request n) :
    commit x.file g v s r =
      if (execute x.file g v s r).isSome then FarmProgram.commit v s r else s := by
  rw [commit,report]
  cases hit : execute x.file g v s r with
  | none => rfl
  | some out =>
    rw [FarmProgram.commit,returned h a hit]
    cases out <;> rfl

theorem history (h : CodeFarmImage.Checked x) (a : Accurate (complete g) v)
    (s : Snapshot n) (rs : List (Request n)) :
    ∃ completed, completed.Sublist rs ∧
      run x.file g v s rs = FarmProgram.run v s completed := by
  induction rs generalizing s with
  | nil => exact ⟨[],.slnil,rfl⟩
  | cons r rs ih =>
    obtain ⟨tail,sub,eq⟩ := ih (commit x.file g v s r)
    have start : run x.file g v s (r :: rs) = FarmProgram.run v (commit x.file g v s r) tail := eq
    rw [committed h a] at start
    split at start
    · exact ⟨r :: tail,.cons_cons r sub,start⟩
    exact ⟨tail,.cons r sub,start⟩

end SoraSwap.CodeFarmRefusal

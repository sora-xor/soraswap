/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPath

/-! Executable tracing in both directions. Every transfer carries one
unit to the same offset at its destination. Each next local debit is
strictly later, even for a self-transfer or a round trip. -/
namespace SoraSwap.FundingRoute
open Ledger (Op Asset State)
open FundingJournal (Journal)
open FundingPorts (Port Inlet Outlet Start Finish Local Cross time)
open FundingPath (Path Direction walk)
open FundingLedger (change)
open FundingUnits (incoming outgoing source target)

variable {n : Nat} {s t : State n} {xs : List (Op n)} {a : Asset}
    {x y z : Port n}

def spend (s t : State n) (xs : List (Op n)) (a : Asset) (x : Port n) :=
  let f := change (.balance a x.1)
  (target f (t.balance a x.1) xs (incoming f (s.balance a x.1) xs x.2)).map (Prod.mk x.1)

def traceBack (s : State n) (xs : List (Op n)) (a : Asset) (y : Port n) :=
  let f := change (.balance a y.1)
  (source f (s.balance a y.1) xs (outgoing f xs y.2)).map (Prod.mk y.1)

def across (xs : List (Op n)) (a : Asset) (rev : Bool) (p : Port n) : Option (Port n) := do
  let .row b k := p.2 | none
  let ⟨coin,.transfer i j q⟩ ← xs[b]? | none
  guard (coin = a ∧ k < q ∧ p.1 = (if rev then j else i))
  return (if rev then i else j,.row b k)

theorem payment (h : Local s t xs a x y) :
    spend s t xs a x = some y ∧ traceBack s xs a y = some x := by
  cases h with
  | @pair i u v edge =>
    obtain ⟨fromRow,toRow,same⟩ := FundingUnits.allocation.mp edge
    have due : target (change (.balance a i)) (t.balance a i) xs
        (incoming (change (.balance a i)) (s.balance a i) xs u) = some v := (FundingUnits.destination (f := change (.balance a i)) (xs := xs)
      (t := t.balance a i)).mpr ⟨toRow,same.symm⟩
    have credited := (FundingUnits.origin (f := change (.balance a i)) (xs := xs)
      (s := s.balance a i)).mpr ⟨fromRow,same⟩
    simp only [spend,traceBack,due,credited,Option.map_some]
    trivial

theorem transfer (h : Cross xs a y x) :
    across xs a false y = some x ∧ across xs a true x = some y := by
  cases h with
  | move hit ok => simp [across,hit,guard,ok]

theorem original (h : Start s xs a x) : across xs a true x = none := by
  obtain ⟨_,p⟩ := x
  cases p with
  | boundary => rfl
  | row =>
    obtain ⟨_,hit,_⟩ := h
    simp [across,hit]

theorem final (h : Finish t xs a y) : across xs a false y = none := by
  obtain ⟨_,p⟩ := y
  cases p with
  | boundary => rfl
  | row =>
    obtain ⟨_,hit,_⟩ := h
    simp [across,hit]

theorem forward (hist : Journal s t xs) (a : Asset) :
    Direction (Local s t xs a) (Cross xs a) (Inlet s xs a) (Finish t xs a)
      (spend s t xs a) (across xs a false) (fun x => xs.length+1 - time 0 x) := by
  refine ⟨fun _ => FundingPorts.forward hist,?_,?_,
    fun h => (payment h).1,fun h => (transfer h).1,final⟩
  · intro x y pair
    rcases FundingPorts.outlet pair.valid.2 with last | ⟨z,via⟩
    · exact .inl last
    · exact .inr ⟨z,via,(via.valid (t := t)).2⟩
  · intro x y z pair via
    have earlier := pair.advances hist
    have limit := pair.valid.2.bound
    rw [via.same] at earlier limit
    omega

theorem reverse (hist : Journal s t xs) (a : Asset) :
    Direction (flip (Local s t xs a)) (flip (Cross xs a)) (Outlet t xs a) (Start s xs a)
      (traceBack s xs a) (across xs a true) (time (xs.length+1)) := by
  refine ⟨fun _ => FundingPorts.backward hist,?_,?_,
    fun h => (payment h).2,fun h => (transfer h).2,original⟩
  · intro x y pair
    rcases FundingPorts.inlet (Local.valid pair).1 with last | ⟨z,via⟩
    · exact .inl last
    · exact .inr ⟨z,via,(via.valid (s := s)).1⟩
  · intro x y z pair via
    rw [Cross.same via]
    exact Local.advances hist pair

abbrev Travel (s t : State n) (xs : List (Op n)) (a : Asset) :=
  Path (Local s t xs a) (Cross xs a)

def start (s : State n) (xs : List (Op n)) (a : Asset) (x : Port n) :=
  match x.2 with
  | .boundary k => decide (k < s.balance a x.1)
  | .row i k => xs[i]?.any fun (op : Op n) => match op.action with
    | .mint j q => decide (op.asset = a ∧ j = x.1 ∧ k < q)
    | _ => false

def finish (t : State n) (xs : List (Op n)) (a : Asset) (x : Port n) :=
  match x.2 with
  | .boundary k => decide (k < t.balance a x.1)
  | .row i k => xs[i]?.any fun (op : Op n) => match op.action with
    | .burn j q => decide (op.asset = a ∧ j = x.1 ∧ k < q)
    | _ => false

theorem starts : start s xs a x = true ↔ Start s xs a x := by
  obtain ⟨j,p⟩ := x
  cases p with
  | boundary => simp [start,Start]
  | row i k =>
    cases h : xs[i]? with
    | none => simp [start,Start,h]
    | some op =>
      obtain ⟨asset,act⟩ := op
      cases act <;> simp [start,Start,h,and_assoc]

theorem finishes : finish t xs a x = true ↔ Finish t xs a x := by
  obtain ⟨j,p⟩ := x
  cases p with
  | boundary => simp [finish,Finish]
  | row i k =>
    cases h : xs[i]? with
    | none => simp [finish,Finish,h]
    | some op =>
      obtain ⟨asset,act⟩ := op
      cases act <;> simp [finish,Finish,h,and_assoc]

def route (s t : State n) (xs : List (Op n)) (a : Asset) (x : Port n) :=
  if start s xs a x then walk (spend s t xs a) (across xs a false) (xs.length+2) x else none

def root (s t : State n) (xs : List (Op n)) (a : Asset) (y : Port n) :=
  if finish t xs a y then walk (traceBack s xs a) (across xs a true) (xs.length+2) y else none

structure Journey (s t : State n) (xs : List (Op n)) (a : Asset) (x y : Port n) : Prop where
  initial : Start s xs a x
  path : Travel s t xs a x y
  last : Finish t xs a y

theorem traversed (hist : Journal s t xs) (beginning : Start s xs a x) :
    ∃ y, Journey s t xs a x y := by
  obtain ⟨y,steps,last⟩ := (forward hist a).existsPath beginning.inlet (Nat.lt_succ_self _)
  exact ⟨y,beginning,steps,last⟩

theorem traced (hist : Journal s t xs) (last : Finish t xs a y) :
    ∃ x, Journey s t xs a x y := by
  obtain ⟨x,steps,first⟩ := (reverse hist a).existsPath last.outlet (Nat.lt_succ_self _)
  exact ⟨x,first,steps.reverse,last⟩

theorem Journey.computed (hist : Journal s t xs) (journey : Journey s t xs a x y) :
    route s t xs a x = some y ∧ root s t xs a y = some x := by
  rw [route,ite_eq_left (starts.mpr journey.initial),root,ite_eq_left (finishes.mpr journey.last)]
  exact ⟨(forward hist a).replay journey.path journey.last (by omega),
    (reverse hist a).replay journey.path.reverse journey.initial
      (Nat.lt_succ_of_le journey.last.outlet.bound)⟩

theorem routed (hist : Journal s t xs) :
    route s t xs a x = some y ↔ Journey s t xs a x y := by
  refine ⟨fun h => ?_,fun p => (p.computed hist).1⟩
  have ok : Start s xs a x := by
    unfold route at h
    split at h <;> first | contradiction | exact starts.mp ‹_›
  obtain ⟨z,j⟩ := traversed hist ok
  cases Option.some.inj ((j.computed hist).1.symm.trans h)
  exact j

theorem rooted (hist : Journal s t xs) :
    root s t xs a y = some x ↔ Journey s t xs a x y := by
  refine ⟨fun h => ?_,fun p => (p.computed hist).2⟩
  have ok : Finish t xs a y := by
    unfold root at h
    split at h <;> first | contradiction | exact finishes.mp ‹_›
  obtain ⟨z,j⟩ := traced hist ok
  cases Option.some.inj ((j.computed hist).2.symm.trans h)
  exact j

end SoraSwap.FundingRoute

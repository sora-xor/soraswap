/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmSeries

/-! Compare numeric replies to fresh estimates derived from the exact
approved batch. The endpoint, contract and reported quantity are all
mandatory. No partial list of successful payments escapes a mismatch. -/
namespace SoraSwap.DlmmVerify
open LiquidityPosted (Manager State Ready)
open PostedHistory (Batch Policy batch)
open MultiSigner (Call)
open DlmmReturn (Notice)
open DlmmPayment (bill Paid)

structure Observation (n : Nat) where
  policy : Policy n
  posted : Batch n
  root : String
  owner : String
  result : Nat

variable {n : Nat} {c : Manager n} {s t z : State n} {o : Observation n} {x : Call n}
    {r : Notice n} {os more : List (Observation n)} {rs : List (Notice n)}

def agrees (o : Observation n) (r : Notice n) :=
  o.root = r.ticket.root ∧ o.owner = r.ticket.contract ∧ o.result = r.result

instance (o : Observation n) (r : Notice n) : Decidable (agrees o r) := by
  unfold agrees
  infer_instance

def one (c : Manager n) (s : State n) (o : Observation n) :=
  (bill o.policy c s o.posted).filter fun pair => decide (agrees o pair.2)

def scan (c : Manager n) (s : State n) : List (Observation n) → Option (State n × List (Notice n))
  | [] => some (s,[])
  | o :: os => do
    let (u,r) ← one c s o
    let (z,rs) ← scan c u os
    return (z,r :: rs)

theorem exact :
    one c s o = some (t,r) ↔ bill o.policy c s o.posted = some (t,r) ∧ agrees o r := by
  simp only [one,Option.filter_eq_some_iff,decide_eq_true_eq]

theorem accepted (ready : Ready c s) (origin : o.posted = batch x)
    (ok : one c s o = some (t,r)) : Paid o.policy c s t x r ∧ agrees o r := by
  obtain ⟨run,returned⟩ := exact.mp ok
  rw [origin] at run
  exact ⟨(DlmmPayment.accepted ready run).2,returned⟩

theorem cons :
    scan c s (o :: os) = some (z,rs) ↔
    ∃ u r tail, one c s o = some (u,r) ∧ scan c u os = some (z,tail) ∧ rs = r :: tail := by
  simp [scan,Option.bind_eq_some_iff,Prod.exists]
  constructor
  · rintro ⟨u,r,hit,z,tail,rest,rfl,rfl⟩
    exact ⟨_,_,hit,_,rest,rfl⟩
  · rintro ⟨u,r,hit,tail,rest,rfl⟩
    exact ⟨_,_,hit,_,_,rest,rfl,rfl⟩

theorem mismatch (ok : bill o.policy c s o.posted = some (t,r))
    (wrong : ¬ agrees o r) : scan c s (o :: os) = none := by
  simp [scan,one,ok,wrong]

theorem append (c : Manager n) (s : State n) (os more : List (Observation n)) :
    scan c s (os ++ more) = do
      let (u,head) ← scan c s os
      let (z,tail) ← scan c u more
      return (z,head ++ tail) := by
  induction os generalizing s with
  | nil =>
    simp only [List.nil_append,scan,Option.bind_eq_bind,Option.bind_some]
    cases scan c s more <;> rfl
  | cons o os ih =>
    simp only [List.cons_append,scan,ih,Option.bind_eq_bind]
    cases one c s o with
    | none => rfl
    | some pair =>
      simp only [Option.bind_some]
      cases scan c pair.1 os with
      | none => rfl
      | some p =>
        simp only [Option.bind_some,pure]
        cases scan c p.1 more <;> rfl

theorem failed (h : scan c s os = none) : scan c s (os ++ more) = none := by
  rw [append,h]; rfl

end SoraSwap.DlmmVerify

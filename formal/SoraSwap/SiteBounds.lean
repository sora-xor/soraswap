/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteCandidates
import SoraSwap.SourceBudget

/-!
Measure every alternative using a fixed asset and action metric.
The largest amount is attained by one choice of the word function,
simultaneously for every request. This is a maximum over source
predictions. A branch may still be infeasible or lack a ledger grant.
-/
namespace SoraSwap.SiteBounds
open SiteCandidates (Context forget candidates)
open SourceBatch (Inputs predict)
open Ledger (Op Asset Action)
open Accounting (sumFor)
open RequestBook (Ticket)

variable {n : Nat} {e : Context n} {env : Inputs n} {key : Ticket}
  {a : Asset} {m : Action n → Nat} {b limit : Nat}

def peak (e : Context n) (a : Asset) (m : Action n → Nat) (key : Ticket) :=
  ((candidates e key.1 key.2).map (sumFor a m)).max?

def within (e : Context n) (a : Asset) (m : Action n → Nat) (key : Ticket) (limit : Nat) :=
  (peak e a m key).any fun x => decide (x ≤ limit)

def value (e : Context n) (a : Asset) (m : Action n → Nat) (key : Ticket) :=
  (peak e a m key).getD 0

def total (e : Context n) (a : Asset) (m : Action n → Nat) (keys : List Ticket) :=
  (keys.map (value e a m)).sum

theorem missing :
    peak e a m key = none ↔
      ∀ input : Inputs n, forget input = e → predict input key.1 key.2 = none := by
  rw [peak,List.max?_eq_none_iff,List.map_eq_nil_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro none input rfl
    cases result : predict input key.1 key.2 with
    | none => rfl
    | some ops => exact (none _ (SiteCandidates.included result)).elim
  intro fail ops mem
  obtain ⟨input,eq,hit⟩ := SiteCandidates.range.mp mem
  rw [fail input eq] at hit
  contradiction

theorem maximum :
    peak e a m key = some b ↔
      (∃ input : Inputs n, forget input = e ∧
        ∃ ops, predict input key.1 key.2 = some ops ∧ sumFor a m ops = b) ∧
      ∀ input : Inputs n, forget input = e →
        ∀ ops, predict input key.1 key.2 = some ops → sumFor a m ops ≤ b := by
  rw [peak,List.max?_eq_some_iff]
  constructor
  · rintro ⟨hit,bounded⟩
    obtain ⟨ops,mem,cost⟩ := List.mem_map.mp hit
    obtain ⟨input,eq,ok⟩ := SiteCandidates.range.mp mem
    refine ⟨⟨input,eq,ops,ok,cost⟩,?_⟩
    rintro other rfl xs yes
    exact bounded _ (List.mem_map.mpr ⟨xs,SiteCandidates.included yes,rfl⟩)
  rintro ⟨⟨input,rfl,ops,ok,cost⟩,bound⟩
  refine ⟨List.mem_map.mpr ⟨ops,SiteCandidates.included ok,cost⟩,?_⟩
  intro v hit
  obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨other,eq,yes⟩ := SiteCandidates.range.mp mem
  exact bound other eq xs yes

theorem guard_iff :
    within e a m key limit = true ↔
      (∃ input : Inputs n, forget input = e ∧ ∃ ops, predict input key.1 key.2 = some ops) ∧
      ∀ input : Inputs n, forget input = e →
        ∀ ops, predict input key.1 key.2 = some ops → sumFor a m ops ≤ limit := by
  rw [within,Option.any_eq_true]
  constructor
  · rintro ⟨v,hit,le⟩
    obtain ⟨⟨input,eq,ops,ok,_⟩,bound⟩ := maximum.mp hit
    exact ⟨⟨input,eq,ops,ok⟩,fun x same xs yes =>
      Nat.le_trans (bound x same xs yes) (of_decide_eq_true le)⟩
  rintro ⟨⟨input,eq,ops,ok⟩,bound⟩
  cases h : peak e a m key with
  | none => rw [missing.mp h input eq] at ok; contradiction
  | some v =>
    obtain ⟨other,same,xs,yes,cost⟩ := (maximum.mp h).1
    exact ⟨v,rfl,decide_eq_true (cost ▸ bound other same xs yes)⟩

theorem bounded (env : Inputs n) (a : Asset) (m : Action n → Nat) (key : Ticket) :
    SourceBudget.value env a m key ≤ value (forget env) a m key := by
  unfold SourceBudget.value value
  cases hit : predict env key.1 key.2 with
  | none => exact Nat.zero_le _
  | some ops =>
    cases h : peak (forget env) a m key with
    | none => rw [missing.mp h env rfl] at hit; contradiction
    | some v => exact (maximum.mp h).2 env rfl ops hit

theorem upper (env : Inputs n) (a : Asset) (m : Action n → Nat) (keys : List Ticket) :
    SourceBudget.amount env a m keys ≤ total (forget env) a m keys := by
  induction keys with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    simp only [SourceBudget.amount,total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bounded ..) ih

def assign (e : Context n) (choose : Ticket → List AssetPath.Site) : Inputs n :=
  ⟨e.network,e.users,e.resolve,
    ⟨e.entries,e.table,e.functions,fun t => choose (t.key,t.request),e.pool,e.hub⟩,e.tick⟩

theorem localize {choose : Ticket → List AssetPath.Site} {ops : List (Op n)}
    (ok : predict (e.atWord (choose key)) key.1 key.2 = some ops) :
    predict (assign e choose) key.1 key.2 = some ops := by
  obtain ⟨t,r,p⟩ := SourceValidity.iff_parsed.mp ok
  obtain ⟨k,q,_⟩ := SourceDirectory.recovered p.restored
  have word : (assign e choose).model.word t = choose key := by
    change choose (t.key,t.request) = _
    rw [k,q]
  apply SourceValidity.iff_parsed.mpr
  refine ⟨t,r,p.restored,p.valid,p.found,p.name,?_,?_,?_⟩
  · rw [word]; exact p.runs
  · rw [← SiteCandidates.price_eq,word]
    exact p.priced
  rw [word]; exact p.aligned

/-- One assignment maximizes every ticket for this asset and metric.
    The same restored ticket cannot encode two distinct request keys. -/
theorem attained (e : Context n) (a : Asset) (m : Action n → Nat) :
    ∃ input : Inputs n, forget input = e ∧
      ∀ key, SourceBudget.value input a m key = value e a m key := by
  have pick : ∀ key : Ticket, ∃ w, ∀ v, peak e a m key = some v →
      ∃ ops, predict (e.atWord w) key.1 key.2 = some ops ∧ sumFor a m ops = v := by
    intro k
    cases h : peak e a m k with
    | none => exact ⟨[],fun _ eq => by contradiction⟩
    | some v =>
      obtain ⟨env,eq,ops,yes,cost⟩ := (maximum.mp h).1
      obtain ⟨word,hit⟩ := SiteCandidates.exact.mp (SiteCandidates.range.mpr ⟨env,eq,yes⟩)
      exact ⟨word,fun _ same => ⟨ops,hit,cost.trans (Option.some.inj same)⟩⟩
  let choose := fun k => Classical.choose (pick k)
  refine ⟨assign e choose,rfl,?_⟩
  intro k
  unfold SourceBudget.value value
  cases h : peak e a m k with
  | none => rw [missing.mp h (assign e choose) rfl]; rfl
  | some v =>
    obtain ⟨ops,ok,cost⟩ := Classical.choose_spec (pick k) v h
    rw [localize (choose := choose) ok]
    exact cost

theorem least (ks : List Ticket) :
    total e a m ks ≤ limit ↔
      ∀ input : Inputs n, forget input = e → SourceBudget.amount input a m ks ≤ limit := by
  constructor
  · rintro bound input rfl
    exact Nat.le_trans (upper ..) bound
  intro bound
  obtain ⟨input,eq,each⟩ := attained e a m
  have same : SourceBudget.value input a m = value e a m := funext each
  simpa only [SourceBudget.amount,same,total] using bound input eq

end SoraSwap.SiteBounds

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultPost

/-! Concrete allowlists for each method. In particular a claim can
only choose a vault via RequestVault at the argument request ID. -/
namespace SoraSwap.CodeVaultFootprint
open CodeVaultBlocks (Action)
open CodeVaultMachine (Cell Event Path Result interpret)
open CodeVaultSpec (key spec casesToCheck exhaustive)
open CodePolicy (Loaded)

def reads : Action → List Cell
  | .deposit => [key 1,key 16,key 32,key 18,key 33,key 34]
  | .request => [key 1,key 7 .rid,key 34,key 16,key 32,key 33,key 19,key 40,key 41,.lit 35]
  | .claim => [key 7 .rid,key 9 .rid,key 12 .rid,key 13 .rid,key 14 .rid,
      key 16 (.field 13),key 18 (.field 13),key 19 (.field 13)]

def writes : Action → List Cell
  | .deposit => [key 33,key 34]
  | .request => [key 34,key 33,key 19,key 7 .rid,key 13 .rid,key 14 .rid,key 12 .rid,
      key 9 .rid,.lit 35,.key 39 (.encoded 10 (.field 35))]
  | .claim => [key 19 (.field 13),key 9 .rid]

def published : Action → List Cell
  | .deposit => [.authority,.field 18,.field 16,.field 32,.qty,.raw 0,.lit 2]
  | .request => [.field 16,.authority,.field 32,.qty,.lit 2]
  | .claim => [.field 7,.authority,.field 18,.field 16,.field 14,.raw 0,.lit 2]

def allowed (a : Action) : Event → Bool
  | .lookup k => (reads a).contains k
  | .write k _ => (writes a).contains k
  | .publish v => (published a).contains v
  | .payment _ _ args => args.all (published a).contains
  | .definition v => a == .request && v == .field 16
  | .test _ _ _ => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p.action) &&
    (if (spec p).final = .returned then
      (CodeVaultDecode.writes (spec p).log).map Prod.fst == writes p.action
    else CodeVaultDecode.packets (spec p).log == [] && CodeVaultDecode.writes (spec p).log == [])

theorem inspected : casesToCheck.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeVaultImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p.action e = true) ∧
    (r.final = .returned → (CodeVaultDecode.writes r.log).map Prod.fst = writes p.action) ∧
    (r.final ≠ .returned → CodeVaultDecode.packets r.log = [] ∧ CodeVaultDecode.writes r.log = []) := by
  rw [CodeVaultTrace.image ok] at seen
  cases Option.some.inj seen
  obtain ⟨all,paths⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inspected p (exhaustive p))
  refine ⟨List.all_eq_true.mp all,fun ret => ?_,CodeVaultPost.clean_abort p⟩
  simp only [ret,↓reduceIte,beq_iff_eq] at paths
  exact paths

theorem read_key (ok : CodeVaultImage.Checked x) (seen : interpret x.file p = some r)
    {k : Cell} (hit : Event.lookup k ∈ r.log) : k ∈ reads p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

theorem publication (ok : CodeVaultImage.Checked x) (seen : interpret x.file p = some r)
    {v : Cell} (hit : Event.publish v ∈ r.log) : v ∈ published p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

end SoraSwap.CodeVaultFootprint

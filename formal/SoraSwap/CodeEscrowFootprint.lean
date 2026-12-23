/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowCommit

/-! Method-specific storage and publication bounds on every path,
including aborts, partial records and malformed events. -/
namespace SoraSwap.CodeEscrowFootprint
open CodeEscrowBlocks (Action)
open CodeEscrowMachine (Cell Event Path Result interpret)
open CodeEscrowSpec (key identifier required spec paths exhaustive)
open CodePolicy (Loaded)

open CodeEscrowDecode (edit writes packets)

def reads : Action → List Cell
  | .create => [key 26,.lit 22]
  | .config => [.lit 22]
  | .main => []
  | .state => [26,16,12,11,7,19,28].map fun i => key i
  | a => .lit 22 :: required.map fun i => key i (identifier (a == .trigger))

def edits : Path → List (Cell × Cell)
  | .create (.paid _) => edit .opened
  | .take b (.transfer ..) => edit (.accepted b)
  | .cancel (.transfer _) => edit .cancelled
  | .refund (.transfer _) => edit .refunded
  | _ => []

def published : Action → List Cell
  | .create => [.lit 10,.authority,.field 22,.asset,.qty,.raw 0]
  | .accept => [.lit 10,.authority,.field 22,.field 14,.field 20,.field 16,.raw 0]
  | .trigger => [.lit 10,.lit 31,.json,.lit 32,.lit 33,.field 22,.field 14,.field 20,.field 16,.raw 0]
  | .cancel => [.lit 10,.authority,.field 22,.field 26,.field 20,.field 16,.raw 0]
  | .refund => [.lit 10,.field 22,.field 26,.field 20,.field 16,.raw 0]
  | _ => []

def allowed (p : Path) : Event → Bool
  | .lookup k => (reads p.action).contains k
  | .write k v => (edits p).contains (k,v)
  | .publish v => (published p.action).contains v
  | .payment _ _ args => args.all (published p.action).contains
  | .test _ _ _ => true
  | .event k => p.action == .trigger && (k == 32 || k == 33)

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p) && writes (spec p).log == edits p &&
    (match (spec p).final with
    | .returned _ => (published p.action != [] || packets (spec p).log == [])
    | .aborted _ _ => packets (spec p).log == [])

set_option maxRecDepth 16384 in
theorem inspected : paths.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeEscrowImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p e = true) ∧ writes r.log = edits p ∧
    (∀ i j, r.final = .aborted i j → packets r.log = []) ∧
    (published p.action = [] → packets r.log = [] ∧ writes r.log = []) := by
  rw [CodeEscrowTrace.image ok] at seen
  cases Option.some.inj seen
  obtain ⟨first,pack⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inspected p (exhaustive p))
  obtain ⟨all,eq⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨List.all_eq_true.mp all,eq_of_beq eq,fun _ _ fail => ?_,fun view => ?_⟩
  · simpa [fail] using pack
  · refine ⟨?_,(eq_of_beq eq).trans ?_⟩
    · cases h : (spec p).final <;> simpa [h,view] using pack
    · cases p <;> simp [Path.action,published,edits] at view ⊢
      all_goals rename_i b _; cases b <;> contradiction

theorem read_key (ok : CodeEscrowImage.Checked x) (seen : interpret x.file p = some r)
    {k : Cell} (hit : Event.lookup k ∈ r.log) : k ∈ reads p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

theorem publication (ok : CodeEscrowImage.Checked x) (seen : interpret x.file p = some r)
    {v : Cell} (hit : Event.publish v ∈ r.log) : v ∈ published p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

end SoraSwap.CodeEscrowFootprint

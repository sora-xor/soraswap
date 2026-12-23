/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaPost

/-! Method-specific storage and publication bounds on every path,
including aborts and the two distinct sources of market IDs. -/
namespace SoraSwap.CodeRwaFootprint
open CodeRwaBlocks (Action)
open CodeRwaMachine (Cell Event Path Result interpret)
open CodeRwaSpec (market ticket bound spec paths exhaustive)
open CodePolicy (Loaded)

def reads : Action → List Cell
  | .issue => [market 2]
  | .report => [market 2,market 18]
  | .window => [market 2]
  | .request => [market 2,market 29,ticket 13,market 18,market 28,market 24,market 25,
      market 26,market 46]
  | .settle => [ticket 13,ticket 30,bound 2,ticket 10,ticket 34,ticket 16,bound 28,
      bound 18,bound 25,ticket 14,ticket 31]
  | .cancel => [ticket 13,ticket 30,ticket 10,ticket 14,ticket 16,bound 18]

def writes : Action → List Cell
  | .issue => [market 2,market 24,market 25,market 26,market 28,market 18,market 29]
  | .report => [market 26,market 28,market 29]
  | .window => [market 46]
  | .request => [market 18,ticket 13,ticket 30,ticket 14,ticket 16,ticket 33,
      ticket 31,ticket 34,ticket 10]
  | .settle => [bound 28,bound 18,ticket 10]
  | .cancel => [bound 18,ticket 10]

def published : Action → List Cell
  | .issue => [.lit 4]
  | .report | .window => [.field 2,.authority,.lit 4]
  | .request => [.field 25,.authority,.subject,.field 24,.qty,.raw 0,.lit 4]
  | .settle => [.field 2,.authority,.field 13,.field 25,.field 31,.subject,.field 14,
      .field 16,.raw 0,.lit 4]
  | .cancel => [.field 13,.authority,.subject,.field 14,.field 16,.raw 0,.lit 4]

def allowed (a : Action) : Event → Bool
  | .lookup k => (reads a).contains k
  | .write k _ => (writes a).contains k
  | .publish v => (published a).contains v
  | .payment _ _ args => args.all (published a).contains
  | .definition v => a == .request && v == .field 25
  | .test _ _ _ => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p.action) &&
    (match (spec p).final with
    | .returned _ =>
      (CodeRwaDecode.writes (spec p).log).map Prod.fst == writes p.action
    | .aborted _ _ => CodeRwaDecode.packets (spec p).log == [] && CodeRwaDecode.writes (spec p).log == [])

theorem inspected : paths.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeRwaImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p.action e = true) ∧
    (∀ v, r.final = .returned v → (CodeRwaDecode.writes r.log).map Prod.fst = writes p.action) ∧
    (∀ i j, r.final = .aborted i j → CodeRwaDecode.packets r.log = [] ∧ CodeRwaDecode.writes r.log = []) := by
  rw [CodeRwaTrace.image ok] at seen
  cases Option.some.inj seen
  obtain ⟨all,paths⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inspected p (exhaustive p))
  refine ⟨List.all_eq_true.mp all,fun _ ret => ?_,fun _ _ fail => ?_⟩
  · simpa [ret] using paths
  · simpa [fail] using paths

theorem read_key (ok : CodeRwaImage.Checked x) (seen : interpret x.file p = some r)
    {k : Cell} (hit : Event.lookup k ∈ r.log) : k ∈ reads p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

theorem publication (ok : CodeRwaImage.Checked x) (seen : interpret x.file p = some r)
    {v : Cell} (hit : Event.publish v ∈ r.log) : v ∈ published p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

end SoraSwap.CodeRwaFootprint

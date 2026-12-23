/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeCommit

/-! Method-specific storage and publication bounds on every path,
including aborts, foreign assets and vault retirements. -/
namespace SoraSwap.CodeBridgeFootprint
open CodeBridgeBlocks (Action)
open CodeBridgeMachine (Cell Event Path Result interpret)
open CodeBridgeSpec (key asset route ticket spec paths exhaustive)
open CodePolicy (Loaded)

def common : List Cell :=
  [route 4,route 27,route 17,route 57,.lit 45,.key 32 (.encoded 31 (.field 57)),
   route 59,.lit 37,asset 22,asset 23,asset 33,asset 34]

def reads : Action → List Cell
  | .register => [.lit 44,key 22 .assetKey,.lit 37,.lit 45,.lit 46]
  | .lock => common ++ [ticket 47,route 48]
  | .finalize => .lit 18 :: ticket 40 :: common

def writes : Path → List Cell
  | .register _ => [22,23,33,28,54].map (fun i => key i .assetKey)
  | .lock _ why =>
    (match why with | .moved .. => [asset 34] | _ => []) ++
      [ticket 47,ticket 49,ticket 50,ticket 51,ticket 52,ticket 53,route 48]
  | .finalize _ why =>
    (match why with | .minted _ => [] | _ => [asset 34]) ++ [ticket 40]
  | _ => []

def published : Action → List Cell
  | .register => [.lit 5,.authority,.field 37,.field 45,.field 46,.raw 0]
  | .lock => [.lit 5,.authority,.field 59,.field 57,.qty,.raw 0]
  | .finalize => [.lit 5,.authority,.field 59,.field 57,.qty,.raw 0,.field 18,.recipient]

def allowed (p : Path) : Event → Bool
  | .lookup k => (reads p.action).contains k
  | .write k _ => (writes p).contains k
  | .publish v => (published p.action).contains v
  | .payment _ _ args => args.all (published p.action).contains
  | .test _ _ _ => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p) &&
    (match (spec p).final with
    | .returned _ =>
      (CodeBridgeDecode.writes (spec p).log).map Prod.fst == writes p
    | .aborted _ _ => CodeBridgeDecode.packets (spec p).log == [] && CodeBridgeDecode.writes (spec p).log == [])

theorem inspected : paths.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeBridgeImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p e = true) ∧
    (∀ v, r.final = .returned v → (CodeBridgeDecode.writes r.log).map Prod.fst = writes p) ∧
    (∀ i j, r.final = .aborted i j → CodeBridgeDecode.packets r.log = [] ∧ CodeBridgeDecode.writes r.log = []) := by
  rw [CodeBridgeTrace.image ok] at seen
  cases Option.some.inj seen
  obtain ⟨all,paths⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inspected p (exhaustive p))
  refine ⟨List.all_eq_true.mp all,fun _ ret => ?_,fun _ _ fail => ?_⟩
  · simpa [ret] using paths
  · simpa [fail] using paths

theorem read_key (ok : CodeBridgeImage.Checked x) (seen : interpret x.file p = some r)
    {k : Cell} (hit : Event.lookup k ∈ r.log) : k ∈ reads p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

theorem publication (ok : CodeBridgeImage.Checked x) (seen : interpret x.file p = some r)
    {v : Cell} (hit : Event.publish v ∈ r.log) : v ∈ published p.action := by
  simpa [allowed] using (bounded ok seen).1 _ hit

end SoraSwap.CodeBridgeFootprint

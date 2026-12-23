/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsOracle
import SoraSwap.OptionsPostedExamples

/-!
Synthetic requests for the three oracle roots. The local fixture resolves
Alice to account zero and designates her as the oracle. These checks stop
at request interpretation and use no signed transaction evidence.
-/
namespace SoraSwap.OptionsOracleExamples

open OptionsOracle (Input Route check checked signatures)
open OptionsPostedExamples (base unit)
open AssetPermitExamples (network users resolve approve body fields)
open AssetPayload (Fields)
open AssetIntent (Ticket)

def manager := {base with
  oracle := 0
  now := fun t => if t.method = "publish_shout_mark" then 3 else 10}

def event : Route → Input 1 1
  | .mark => .mark ⟨0,15_000,3,1,3⟩
  | .shout => .publish ⟨0,.shout 12_500,10,2,10⟩
  | .outperformance => .publish
    ⟨0,.outperformance (125 * 10^26) unit (-100) 2500,10,3,10⟩

def mark (id : String) : Fields :=
  [("oracle_slot","3"),("position_id",id),("mark_price_bps","15000"),("attestation_hash","1")]

def spread (amount : String) : Fields :=
  [("series_id","7"),("final_mark",amount),("final_quote_mark","1"),
    ("base_return_bps","-100"),("quote_return_bps","2500"),("oracle_slot","10"),
    ("attestation_hash","3")]

def args : Route → Fields
  | .mark => mark "1"
  | .shout => [("series_id","7"),("final_mark_bps","12500"),("oracle_slot","10"),
      ("attestation_hash","2")]
  | .outperformance => spread "1.25"

def request (r : Route) (xs : Fields) : Ticket :=
  (approve "options.factory" r.method r.signature.params xs []).ticket

theorem envelope (r : Route) (xs : Fields) (shape : (xs.map Prod.fst).isPerm r.signature.keys = true) :
    (request r xs).check network users signatures = true := by
  have outer : (request r xs).fields =
      fields "options.factory" r.method (AssetPayload.encode xs) :=
    body _ _ _ (fun _ => AssetPayload.framed)
  have mem : r.signature ∈ signatures := by cases r <;> decide +kernel
  apply AssetIntent.check_iff.mpr
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,mem,?_⟩
  all_goals rw [outer]
  · rfl
  · rfl
  · rfl
  · rfl
  change AssetPayload.read r.signature (AssetPayload.encode xs) = some xs
  have good := OptionsOracle.schemas.2 _ mem
  rw [AssetABI.Signature.good,Bool.and_eq_true,List.all_eq_true] at good
  exact (AssetPayload.read_iff (fun k h => of_decide_eq_true (good.2 k h))).mpr
    ⟨List.isPerm_iff.mp shape,rfl⟩

def ticket (r : Route) := request r (args r)

theorem accepted (r : Route) : check network users resolve manager (ticket r) (event r) = true := by
  rw [ticket,check,envelope r (args r) (by cases r <;> decide +kernel)]
  cases r <;> decide +kernel

theorem exact (r : Route) (a : Input 1 1) :
    check network users resolve manager (ticket r) a = true ↔ a = event r := by
  constructor
  · exact fun h => (checked.mp h).unique (checked.mp (accepted r))
  · rintro rfl
    exact accepted r

theorem rejected (r : Route) :
    check network users resolve {manager with oracle := 1} (ticket r) (event r) = false ∧
    check network users resolve {manager with address := "other"} (ticket r) (event r) = false ∧
    check network users resolve {manager with now := fun _ => 0} (ticket r) (event r) = false := by
  have pass := checked.mp (accepted r)
  refine ⟨Bool.eq_false_iff.mpr ?_,Bool.eq_false_iff.mpr ?_,Bool.eq_false_iff.mpr ?_⟩
  · intro ok
    exact (by decide : (0 : Fin 3) ≠ 1) (Option.some.inj (pass.caller.symm.trans (checked.mp ok).caller))
  · intro ok
    exact (by decide : manager.address ≠ "other") (pass.address.symm.trans (checked.mp ok).address)
  · intro ok
    have impossible : 0 = (event r).now := (checked.mp ok).clock
    cases r <;> contradiction

theorem malformed :
    check network users resolve manager (request .mark (mark "2")) (event .mark) = false ∧
    check network users resolve manager (request .mark (mark "01")) (event .mark) = false ∧
    check network users resolve manager (request .outperformance (spread "1.250"))
      (event .outperformance) = false := by
  rw [check,check,check,envelope .mark (mark "2") (by decide +kernel),
    envelope .mark (mark "01") (by decide +kernel),
    envelope .outperformance (spread "1.250") (by decide +kernel)]
  decide +kernel

end SoraSwap.OptionsOracleExamples

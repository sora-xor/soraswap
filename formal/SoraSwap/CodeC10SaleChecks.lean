/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SaleHelper
import SoraSwap.SalePostedExamples

/-! Exercise approval selection, the domain guard, both tail branches,
and interruption after the second step using public synthetic terms. -/
namespace SoraSwap.CodeC10SaleChecks
open SalePostedExamples
open PostedHistory (batch)
open CodeC10Sale (review remainder)
open CodeC10SaleHelper (payment replay)
open CodeC10Guarded (Bundle Answers)
open SeedExamples (Item approve instantiate call selected)
open SalePosted (Route)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

theorem single (s : SalePosted.State 4) (homes : List String) :
    review policy manager s [batch launch] homes =
    (if homes = ["test"] then SalePosted.step policy manager s (batch launch) else none) := by
  simp only [review,picked.1,Option.bind_eq_bind,Option.bind_some]
  change (if Route.create.name = Route.create.name ∧ homes = ["test"] then
    SalePosted.step policy manager s (batch launch) else none) = _
  simp

theorem reviewed :
    review policy manager start [batch launch] ["test"] = some created ∧
    review policy manager start [batch launch] ["other"] = none ∧
    review policy manager start [batch launch] [] = none ∧
    review policy manager start [batch launch] ["test","test"] = none ∧
    review policy manager start [batch launch,batch launch] ["test"] = none ∧
    review policy manager created [batch launch] ["test"] = none := by
  simp only [single,steps.1]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  simp only [SalePosted.step,picked.1,Option.bind_eq_bind,Option.bind_some]
  rfl

def full := {terms with seed := 4 * unit}
def reserve := {manager with factory := {manager.factory with terms := fun _ => full}}
def keep : Item :=
  ⟨approve "launchpad.sale_factory" "create_token_sale" Route.create.signature.params
    [("sale","example"),("owning_domain","test"),("sale_asset","sale"),("payment_asset","base"),
     ("treasury","treasury"),("initial_supply","10"),("claim_inventory","6"),
     ("seed_inventory","4"),("unit_price","1.25"),("soft_cap","1"),
     ("hard_cap","5"),("claim_start_slot","10"),("claim_end_slot","20")]
    [.register (.param "sale_asset"),
     .mint (.param "sale_asset") (.fixed 1) (.param "initial_supply")],
    SaleIssuance.Projection.issue full,
    ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def reserved := SalePosted.issued start 0 0
  ⟨Ledger.commit deny opening (call keep).inv.ops,Launchpad.initial (6 * unit) (4 * unit),10 * unit⟩

theorem retained :
    review (SeedExamples.policy [keep]) reserve start [batch (call keep)] ["test"] = some reserved ∧
    reserved.ledger.balance 20 1 = 10 * unit ∧ reserved.ledger.balance 20 2 = 0 ∧
    reserved.ledger.policy 20 = .closed ∧ (call keep).inv.ops.length = 2 := by
  have ok := selected (items := [keep]) (i := keep) (by decide +kernel) (.head _)
  simp only [review,SalePosted.step,ok,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem treasury {files} (images : Bundle files) :
    let pay := CodeC10Guarded.replies .sale true false
    let skip := CodeC10Guarded.replies .sale false false
    replay files terms pay SeedExamples.allow opening = some created.ledger ∧
    replay files terms pay deny opening = none ∧
    Ledger.commit deny opening (SaleIssuance.Projection.issue terms) = opening ∧
    replay files full skip deny opening = some reserved.ledger := by
  have send : Answers (payment terms) (CodeC10Guarded.replies .sale true false) := by
    constructor <;> decide +kernel
  have skip : Answers (payment full) (CodeC10Guarded.replies .sale false false) := by
    constructor <;> decide +kernel
  simp only [CodeC10SaleHelper.exact images (u := terms) (by decide) send,
    CodeC10SaleHelper.exact images (u := full) (by decide) skip]
  exact ⟨rfl,rfl,rfl,rfl⟩

end SoraSwap.CodeC10SaleChecks

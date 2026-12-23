/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRealization
import NativeHandlerPayment

/-!
The signed reserve payment and the concrete Iroha transfer handler share
a single final ledger. The extra debit allowance is zero for every key.
-/
namespace SoraSwap.NativeHandlerReceipt

open NativeOwnerPayment (Paid users history allow accepted encoding protect)
open NativeHandlerPayment (world payment occurrence)
open NativeFunding (payer vault transfer initial)
open NativeScaleExamples (m)
open NativeOwnerDelivery (delivery)
open NativeEffectCheck (check)
open SignedFunding (unit root start)
open Iroha.Isi.Asset.Numeric (W)
open AssetAccess (Entry approved origins)

def rows : List NativeEffects.Segment := [⟨[],transfer,[]⟩]
def noneAllowed (_ : Iroha.AssetKey) : Nat := 0

/-- Omission, duplication, wrong recipient, wrong amount and insufficient
    funds are all rejected. The two auxiliary transfers exactly cancel. -/
theorem controls :
    check initial rows [transfer] noneAllowed = true ∧
    check initial rows [] noneAllowed = false ∧
    check initial rows [transfer,transfer] noneAllowed = false ∧
    check initial rows [.move payer payer unit] noneAllowed = false ∧
    check initial rows [.move payer vault (unit + 1)] noneAllowed = false ∧
    check initial [⟨[],transfer,[]⟩,⟨[],transfer,[]⟩] [transfer,transfer] noneAllowed = false ∧
    check initial [⟨[transfer,.move vault payer unit],transfer,[]⟩] [transfer] noneAllowed = false ∧
    check initial [⟨[transfer,.move vault payer unit],transfer,[]⟩] [transfer] (fun _ => unit) =
      true := by
  decide +kernel

def Settled (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ Paid entries e delivery ∧
    ∃ u : W, payment.run world = .ok ((),u) ∧ payment.trace world = [transfer] ∧
      u.fam.transcript.pending = [occurrence] ∧
      check initial rows (NativeRealization.expected m start (history e delivery)) noneAllowed =
        true ∧
      NativeRealization.Report entries users start (history e delivery)
        (allow (accepted delivery)) 369 encoding protect m initial initial u.ledger rows u.ledger noneAllowed ∧
      u.ledger.bal payer = none ∧ u.ledger.bal vault = some unit ∧
      u.ledger.supply payer.definition = unit

theorem settled {entries : List Entry} (ok : approved entries)
    (included : root ∈ origins entries .transfer) : Settled entries := by
  obtain ⟨_,_,e,mem,name,paid⟩ := NativeOwnerPayment.settled ok included
  refine ⟨e,mem,name,paid,?_⟩
  obtain ⟨_,_,_,_,_,_,same,f,signed,_,replayed,_⟩ := paid
  obtain ⟨u,run,events,posting,pending,_,_,_,_,balances⟩ := NativeHandlerPayment.executed
  have actual : Iroha.replay [transfer] initial = .ok u.ledger := by
    rw [← events]
    exact Iroha.run_replay run
  have eq : f = u.ledger := Except.ok.inj (replayed.symm.trans actual)
  subst f
  have pass : check initial rows (NativeRealization.expected m start (history e delivery))
      noneAllowed = true := by
    rw [NativeRealization.expected,same]
    exact controls.1
  have executed : NativeHandlerSegments.Segmented initial rows u.ledger :=
    .cons (.issued (.send ..) run posting events) (.empty _)
  exact ⟨u,run,events,pending,pass,NativeRealization.realize rfl signed executed pass,balances⟩

end SoraSwap.NativeHandlerReceipt

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeHandlerReceipt.controls, `SoraSwap.NativeHandlerReceipt.settled] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked a signed payment through the transfer handler and rejected changed receipts"

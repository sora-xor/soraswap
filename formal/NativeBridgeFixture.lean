/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeCredits

/-!
A synthetic retry from a previously proven, pending burn. The proof checks
the public Settle handler with a direct release kernel, one route and one
revision. The payout's network pays XOR and one other network pays KUSD,
like Taira's routes. The starting pending record is an input. No source proof, real
governance authorization or deployment evidence is inferred.
-/
namespace SoraSwap.NativeBridgeFixture
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgePayout (record Release)
open BridgeClaims (Payout)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def escrow : AccountId := ⟨11⟩
def beneficiary : AccountId := ⟨42⟩
def sink : AccountId := ⟨43⟩
def asset : AssetDefId := ⟨10⟩
def kusd : AssetDefId := ⟨12⟩

/-- The same fields as the synthetic C10 bridge retirement ticket.
    One whole XOR pays a seven-quantum fee. -/
def payout : Payout := ⟨56,7,3,10^9,41,42,7,10^9⟩

def kernel : Kernel Unit where
  prepare := fun _ _ _ purpose authority src dst qty =>
    if purpose = .sccpRelease ∧ authority = escrow ∧ src = ⟨escrow,asset,.global⟩ ∧
        (dst = ⟨beneficiary,asset,.global⟩ ∨ dst = ⟨sink,asset,.global⟩) ∧ 0 < qty
    then some ⟨src,dst,[],()⟩
    else none

def env : Env Unit where
  kernel := kernel
  asset := fun network => if network = 9 then kusd else asset
  maxLeaves := 1
  messageId := fun _ _ _ _ _ _ _ => 0
  classify := fun _ l r =>
    if r = payout.recipient then some (.creditable beneficiary (l.account beneficiary)) else none
  classifyRefundSender := fun _ _ _ => none
  refused := fun _ _ _ _ => none
  validRecipient := fun _ _ _ => false
  validSender := fun _ => false
  laneAmount := fun _ _ => false

def initial : Iroha.Ledger where
  spec := fun d => if d = asset then some ⟨some 9⟩ else none
  bal := fun k => if k = ⟨escrow,asset,.global⟩ then some (3 * 10^28) else none
  supply := fun d => if d = asset then 3 * 10^28 else 0
  account := fun a => decide (a = escrow ∨ a = beneficiary ∨ a = sink)

def revision : Rev :=
  ⟨.bidirectional,3 * 10^9,4 * 10^9,0,false,false,false,false,1⟩

def route : Route := ⟨escrow,0,[(payout.revision,revision)]⟩

def pending : InRec := {record payout with status := .pending .held}

def opening : State Unit where
  height := 2
  now := 2
  params := some ⟨true,1,10,7⟩
  degraded := 0
  routes := [(payout.network,route)]
  inbound := fun i => if i = payout.burn then some pending else none
  outbound := fun _ => none
  byNonce := fun _ => none
  pendingIn := fun k => if k = (payout.network,payout.revision) then 1 else 0
  pendingOut := fun _ => 0
  refunds := fun _ => 0
  refundShortfall := fun _ => none
  cutoff := fun _ => none
  finality := fun _ _ => ⟨0,0,0⟩
  pinned := fun _ => none
  sourceHead := fun _ _ => none
  checkpoint := fun _ _ _ => none
  exposure := fun _ => false
  latestDeadline := fun _ => 0
  clock := 2
  grace := 1
  unlock := fun i => if i = payout.burn then some 2 else none
  released := fun _ => 0
  pendingFace := fun k => if k = (payout.network,payout.revision) then payout.face else 0
  client := fun _ => ⟨0,none,0⟩
  frozenAt := fun _ => 0
  recon := fun _ => none
  forgedMints := fun _ => false
  leaves := 0
  fastTaira := fun _ => false
  fastDestination := fun _ => false
  event := fun _ _ => none
  lc := 0
  learned := fun _ _ => 0
  feeSink := some sink
  selfClaim := false
  pol := ()

def start : World (State Unit) :=
  ⟨initial,⟨fun _ => [],fun _ => [],fun _ => none⟩,opening⟩

def wire : Wire := ⟨fun _ _ _ => none,fun a r => decide (a = beneficiary ∧ r = payout.recipient)⟩

def retry := Settle.exec env wire beneficiary (.inbound payout.burn)

def finish : World (State Unit) :=
  match retry.run start with
  | .ok (_,v) => v
  | .error _ => start

theorem decision :
    decideInbound env opening initial payout.burn =
      .release none (10^9) [(beneficiary,10^9 - 7),(sink,7)] := by decide +kernel

theorem applied : retry.run start = .ok ((),finish) := by
  have success : (retry.run start).isOk = true := by decide +kernel
  unfold finish
  cases h : retry.run start with
  | error err => rw [h] at success; contradiction
  | ok pair => cases pair; rfl

theorem released : Release env start payout finish :=
  ⟨.retry (wire := wire) (who := beneficiary) applied,by decide +kernel,by decide +kernel⟩

theorem amounts :
    finish.ledger.amount ⟨escrow,asset,.global⟩ = 2 * 10^28 ∧
    finish.ledger.amount ⟨beneficiary,asset,.global⟩ = (10^9 - 7) * 10^19 ∧
    finish.ledger.amount ⟨sink,asset,.global⟩ = 7 * 10^19 ∧
    finish.ledger.supply asset = 3 * 10^28 := by decide +kernel

end SoraSwap.NativeBridgeFixture

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeFixture.decision,
      `SoraSwap.NativeBridgeFixture.applied,
      `SoraSwap.NativeBridgeFixture.released,
      `SoraSwap.NativeBridgeFixture.amounts] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

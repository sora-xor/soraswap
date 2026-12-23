/- SPDX-License-Identifier: Apache-2.0 -/
import C10BridgeStorage
import SoraSwap.KeyedBridge
import SoraSwap.KeyedAccounting
import SoraSwap.BridgeWritePrivacy

/-! Connect the signed C10 retirement to the independently authenticated
transaction and keyed contract table. Endpoint agreement alone cannot
establish the order or completeness of a block's interior capture. -/
namespace KeyedStatePath
open SoraSwap
open BridgePath (bridge root region)
open BridgeRetirement (Book Permit Item Trace)
open BridgePosted (Manager Route)
open CodeC10ArgumentBrowser (Seed Bound prepare)
open CodeC10GuestCalls (Invocation Origin)
open BridgeDisclosure (ProtectedDelivery)
open BridgeExecution (Supplied)
open BridgeIsolation (Independent)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open NoritoChecksum (Bytes)
open SignerTimeline (Population Event)

set_option Elab.async false
set_option maxRecDepth 32768

open BridgeStorageEffect (balance Effect)
open BridgeStorageDelta (Patch)
open StatePoint (Proof Store commitment)
set_option maxHeartbeats 30000000

variable {n : Nat} {users : MultiSigner.Directory} {k : Nat} {j : Invocation}
  {m : Manager n} {r : Resolution n} {t : Ticket} {p : Permit n} {x : Item n}
  {s u : Book n} {ps : List (Permit n)} {xs : List (Item n)}
  {xor : Ledger.Asset} {a : IdSyntax.Profile}
  {out : CodeC10Region.Store} {encode : Fin n → Bytes}

theorem retirement {pin : KeyedReceipt.Pin} {pop : Population} {chain : UInt16} {d : BrowserSubmission.Delivery (pop.context k)}
    {seed : Seed} {vs : AssetValues.Values} {payload : Bytes} {policy : SettlementPrivacy.Policy}
    {ins : PrincipalAudit.Inputs pop} {before after : List (Event pop)}
    (h : Trace m.registry xor s ps xs u) {i : Nat}
    (atPair : (ps.zip xs)[i]? = some (p,x))
    (input : BridgeAdmission.read m r users k t x.paid x.auth = some x)
    (entry : seed.source ∈ bundle)
    (site : CodeC10Chain.Location compiled seed.source seed.ctx.image seed.root)
    (fresh : seed.cursor = CodeC10ArgumentHeap.fresh)
    (valid : AssetIntent.Valid pin.network users AssetSignatures.all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (restored : WriterBody.restore users k d.sent.req = some t)
    (approved : CodeC10ArgumentSelection.authorize a chain users k seed d = some payload)
    (prepared : prepare a chain users k d seed = some j)
    (directory : BridgeRecipient.Directory a chain r encode)
    (linked : BridgeComparisonPath.review a m x encode j = some out)
    (screen : BridgeDisclosure.check policy ins before k d out after = true)
    {db : Store} {proofs : List Proof} {coin : String} {patch : Patch}
    (writes : BridgeWritePrivacy.check policy before k d out patch after = true)
    (trust : CodeC10Cells.Trust db proofs)
    (storage : BridgeStorageAudit.review ⟨a,chain⟩ m r p coin (balance s ps i p)
      (commitment db) proofs j = some patch)
    {auth : KeyedReceipt.Authority} {rec : KeyedReceipt.Receipt}
    {block : KeyedBridge.Block} {pre post : KeyedWorld.World}
    (receipt : KeyedReceipt.Accepted auth rec) (same : KeyedReceipt.link pin d rec = true)
    (safe : KeyedBridge.Safe rec.block block pre post)
    (table : KeyedBridge.check rec.block block (BridgeStorageTerms.scope ⟨a,chain⟩ m p coin)
      proofs patch = true)
    (keep : patch.lockPath ∉ KeyedDelta.writes block.back)
    (retain : patch.messagePath ∉ KeyedDelta.writes block.back) :
    KeyedReceipt.SameDelivery auth pin d rec ∧
    CredentialBinding.Confirmed policy.derive d.sent (SignatureEncoding.encode rec.signature) ∧
    ProtectedDelivery policy ins before k d out after ∧
    BridgeWritePrivacy.ProtectedWrites policy before k d out patch after block ∧
    BridgeAdmission.Fields m r users k t p ∧ Independent j out ∧
    Settlement.operation m.registry x.call = none ∧
    KeyedBridge.Applied pre post block (BridgeStorageTerms.scope ⟨a,chain⟩ m p coin) db proofs patch ∧
    ∃ b b', BridgeCheckpoint.Position m.registry xor s ps xs i p x b b' ∧
      b'.cash.locked p.key + BridgeClaims.units p.payout = b.cash.locked p.key ∧
      StateCell.decode ⟨a,chain⟩ BridgeStorageWire.reserve.slot (block.enter patch.lockPath) =
        some (some (.quantity (b.cash.locked p.key))) ∧
      StateCell.decode ⟨a,chain⟩ BridgeStorageWire.reserve.slot (block.final.image patch.lockPath) =
        some (some (.quantity (b'.cash.locked p.key))) ∧
      StateCell.decode ⟨a,chain⟩ BridgeStorageWire.consumed.slot (block.final.image patch.messagePath) =
        some (some (.integer 1)) ∧
      block.final.image patch.messagePath = patch.stage (StatePoint.read db) patch.messagePath := by
  obtain ⟨fields,_,idle,_,_,_,independent,protectedDelivery,evidence,recorded,_⟩ :=
    BridgeStoragePath.retirement h atPair input entry site fresh valid typed restored approved prepared
      directory linked screen trust storage
  obtain ⟨b,b',pos⟩ := BridgeCheckpoint.locate h atPair
  have effect := BridgeStorageEffect.indexed pos evidence
  obtain ⟨delivery,signature⟩ := KeyedReceipt.signed receipt same protectedDelivery
  have applied := KeyedBridge.checked recorded safe table
  obtain ⟨old,_,new,marked,last⟩ := KeyedBridge.closing effect applied keep retain
  have secure := BridgeWritePrivacy.checked screen writes evidence applied keep retain
  exact ⟨delivery,signature,protectedDelivery,secure,fields,independent,idle,applied,
    b,b',pos,pos.funds.2,old,new,marked,last⟩

end KeyedStatePath

open Lean in
run_elab do
  for name in #[
      `KeyedStatePath.retirement] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

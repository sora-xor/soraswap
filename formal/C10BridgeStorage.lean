/- SPDX-License-Identifier: Apache-2.0 -/
import C10BridgeComparison
import SoraSwap.BridgeStorageJournal
import SoraSwap.BridgeStorageOrigin

/-! Retirement on the retained bridge image. Replay the storage requests
and responses of the admitted delivery using a private opening witness.
The result concerns the proposed overlay before durable host commit. -/
namespace BridgeStoragePath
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

theorem plan : BridgeStoragePlan.check raw12 region = true := by decide +kernel

theorem layout : BridgeStorageWire.layout raw12 := by decide +kernel

theorem encoded : BridgeStorageWire.envelope (StateRoot.utf8 "TreasuryAccount") =
    NoritoChecksum.little (CodeC10Literals.finish raw12 29 - CodeC10Literals.start raw12 29)
      (CodeC10Header.part raw12.raw (CodeC10Literals.start raw12 29)
        (CodeC10Literals.finish raw12 29 - CodeC10Literals.start raw12 29)) := by decide +kernel

variable {n : Nat} {users : MultiSigner.Directory} {k : Nat} {j : Invocation}
  {m : Manager n} {r : Resolution n} {t : Ticket} {p : Permit n} {x : Item n}
  {s u : Book n} {ps : List (Permit n)} {xs : List (Item n)}
  {xor : Ledger.Asset} {network : Bytes} {a : IdSyntax.Profile}
  {out : CodeC10Region.Store} {encode : Fin n → Bytes}

theorem scheduled {bs : Bytes}
    (origin : Origin compiled bundle j) (name : j.source.name = Route.finalize.name)
    (args : Supplied j a 0 bs bs) (done : j.done = some out) :
    ∃ windows, BridgeStorageTrace.capture j = some windows ∧
      windows.map BridgeStorageTrace.Window.site = BridgeStoragePlan.suffix 1616 := by
  obtain ⟨file,entry⟩ := BridgePath.located origin.location name
  have valid : BridgeExecution.Image j.image.file region := by
    rw [file]; exact BridgeComparisonPath.image
  have pc : j.root.address / 4 = 1616 := by rw [entry]; rfl
  exact BridgeStorageTrace.scheduled valid (by rw [file]; exact plan) origin.location.root pc args done

/-- One index determines the scheduled amount, the signed guest call
and the opening book. The opening proofs are private to this audit. -/
theorem retirement {pop : Population} {chain : UInt16} {d : BrowserSubmission.Delivery (pop.context k)}
    {seed : Seed} {vs : AssetValues.Values} {payload : Bytes} {policy : SettlementPrivacy.Policy}
    {ins : PrincipalAudit.Inputs pop} {before after : List (Event pop)}
    (h : Trace m.registry xor s ps xs u) {i : Nat}
    (atPair : (ps.zip xs)[i]? = some (p,x))
    (input : BridgeAdmission.read m r users k t x.paid x.auth = some x)
    (entry : seed.source ∈ bundle)
    (site : CodeC10Chain.Location compiled seed.source seed.ctx.image seed.root)
    (fresh : seed.cursor = CodeC10ArgumentHeap.fresh)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (restored : WriterBody.restore users k d.sent.req = some t)
    (approved : CodeC10ArgumentSelection.authorize a chain users k seed d = some payload)
    (prepared : prepare a chain users k d seed = some j)
    (directory : BridgeRecipient.Directory a chain r encode)
    (linked : BridgeComparisonPath.review a m x encode j = some out)
    (screen : BridgeDisclosure.check policy ins before k d out after = true)
    {db : Store} {proofs : List Proof} {coin : String} {patch : Patch}
    (trust : CodeC10Cells.Trust db proofs)
    (storage : BridgeStorageAudit.review ⟨a,chain⟩ m r p coin (balance s ps i p)
      (commitment db) proofs j = some patch) :
    BridgeAdmission.Fields m r users k t p ∧ p.authority = m.controls.proofAuthority ∧
    Settlement.operation m.registry x.call = none ∧ Origin compiled bundle j ∧
    Bound a chain d t vs seed j ∧ BridgeRecipient.Signed a chain t r p.vault j ∧
    Independent j out ∧ ProtectedDelivery policy ins before k d out after ∧
    BridgeStorageAudit.Evidence ⟨a,chain⟩ m r p coin (balance s ps i p) db proofs j patch ∧
    BridgeStorageJournal.Recorded (BridgeStorageTerms.scope ⟨a,chain⟩ m p coin) db proofs patch ∧
    BridgeStorageOrigin.Inputs (BridgeStorageTerms.scope ⟨a,chain⟩ m p coin) db
      m.treasury p.vault (encode p.vault) ∧ Supplied j a 0 (encode p.vault) (encode p.vault) ∧
    ∃ b b', BridgeRetirement.Retired m.registry xor b b' p x ∧
      Effect (BridgeStorageTerms.scope ⟨a,chain⟩ m p coin) p b b' db patch := by
  have member : (p,x) ∈ ps.zip xs := List.mem_iff_getElem?.mpr ⟨i,atPair⟩
  obtain ⟨fields,authority,idle,origin,bound,signed,independent,protectedDelivery⟩ :=
    BridgeComparisonPath.retirement h member input entry site fresh valid typed restored approved
      prepared directory linked screen
  obtain ⟨_,done,args⟩ :=
    BridgeComparisonPath.sameInputs fields (h.authorities _ member).1 bound directory linked
  have name : j.source.name = Route.finalize.name := by
    rw [← bound.root,← valid.name,fields.signature]
    rfl
  have order := scheduled origin name args done
  have evidence := BridgeStorageAudit.checked trust order storage
  exact ⟨fields,authority,idle,origin,bound,signed,independent,protectedDelivery,evidence,
    BridgeStorageJournal.valid trust storage order,BridgeStorageOrigin.origin directory evidence,
    args,BridgeStorageEffect.agrees h atPair evidence⟩

end BridgeStoragePath

open Lean in
run_elab do
  for name in #[
      `BridgeStoragePath.plan,
      `BridgeStoragePath.layout,
      `BridgeStoragePath.encoded,
      `BridgeStoragePath.scheduled,
      `BridgeStoragePath.retirement] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedDelta
import SoraSwap.BridgeDisclosure

/-! An authenticated execution contributes *both* complete-State roots.
The caller selects the network, height, header and schema independently.
Native authentication is a premise, never an untrusted success flag. -/
namespace SoraSwap.KeyedReceipt
open KeyedWorld (World root)
open StateRoot (Bytes Word)
open BrowserSubmission (Delivery)
open SignatureEncoding (encode)
open SignerTimeline (Population Event)

structure Pin where
  network : Bytes
  height : Nat
  header : Word
  schema : Word
  deriving DecidableEq

structure Cut where
  pin : Pin
  global : Bool
  parent : Word
  result : Word

structure Receipt where
  block : Cut
  payload : Bytes
  signature : Bytes

/-- The semantics of these two predicates come from the independently
anchored block verifier, native inclusion check and canonical transaction
encoding. Neither is inferred from local point proofs. -/
structure Authority where
  certified : Cut → Prop
  externalSuccess : Cut → Bytes → Bytes → Prop

def Accepted (auth : Authority) (receipt : Receipt) :=
  auth.certified receipt.block ∧
  auth.externalSuccess receipt.block receipt.payload receipt.signature

def Anchored (cut : Cut) (s t : World) :=
  cut.parent = root cut.pin.schema s ∧ cut.result = root cut.pin.schema t

def link {ctx : SignedCalls.Context} (pin : Pin) (d : Delivery ctx) (rec : Receipt) :=
  decide (rec.block.pin = pin ∧ rec.block.global = true ∧ 2 ≤ pin.height ∧
    pin.network = d.sent.net.bytes ∧ rec.payload = d.prep.raw.payload ∧
    rec.payload = d.sent.exchange.localPayload ∧
    ctx.fields d.sent.req.body "signature_b64" = some (encode rec.signature))

structure SameDelivery {ctx : SignedCalls.Context} (auth : Authority) (pin : Pin)
    (d : Delivery ctx) (rec : Receipt) : Prop where
  certified : auth.certified rec.block
  chain : rec.block.pin = pin ∧ rec.block.global = true ∧ 2 ≤ pin.height
  network : pin.network = d.sent.net.bytes
  committed : auth.externalSuccess rec.block d.sent.exchange.localPayload rec.signature
  original : rec.payload = d.prep.raw.payload
  posted : ctx.fields d.sent.req.body "transaction_payload_b64" = some (encode rec.payload)
  signature : ctx.fields d.sent.req.body "signature_b64" = some (encode rec.signature)
  authorized : BrowserSubmission.Bound d (encode rec.signature)

variable {auth : Authority} {pin : Pin} {rec : Receipt} {cut : Cut}
  {pop : Population} {k : Nat} {policy : SettlementPrivacy.Policy}
  {ins : PrincipalAudit.Inputs pop} {before after : List (Event pop)}
  {d : Delivery (pop.context k)} {out : CodeC10Region.Store}

theorem signed (receipt : Accepted auth rec) (ok : link pin d rec = true)
    (screen : BridgeDisclosure.ProtectedDelivery policy ins before k d out after) :
    SameDelivery auth pin d rec ∧
      CredentialBinding.Confirmed policy.derive d.sent (encode rec.signature) := by
  obtain ⟨selected,scope,height,chain,payload,localBytes,sig⟩ := of_decide_eq_true ok
  obtain ⟨attestation,bound,confirmed⟩ := screen.attested
  cases Option.some.inj (bound.evidence.signature.symm.trans sig)
  exact ⟨⟨receipt.1,⟨selected,scope,height⟩,chain,localBytes ▸ receipt.2,payload,
    by rw [payload]; exact bound.transaction,sig,bound⟩,confirmed⟩

theorem tables {s t : World} {a b : KeyedImage.Extract} {c : KeyedImage.Codec}
    {es : List StateJournal.Event} (roots : Anchored cut s t)
    (codec : c.Faithful) (first : KeyedPages.Safe cut.pin.schema s a.pages)
    (last : KeyedPages.Safe cut.pin.schema t b.pages)
    (ok : KeyedDelta.check cut.pin.schema cut.parent cut.result c a b es = true) :
    KeyedDelta.Verified c s t a b es := by
  rw [roots.1,roots.2] at ok
  exact KeyedDelta.checked codec first last ok

end SoraSwap.KeyedReceipt

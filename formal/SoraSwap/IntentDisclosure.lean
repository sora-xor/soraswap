/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IntentHandoff
import SoraSwap.PayloadDisclosure
import SoraSwap.QuoteTerms

/-! What the verifier sees for a checked payment. At a fixed ABI,
profile and chain, byte equality is equivalent to agreement on the
listed observations. The prefix itself is visible in full. -/
namespace SoraSwap.IntentDisclosure

open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetValues (Values)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open ArgumentObject (bytes)
open ArgumentOperands (Bound)
open PayloadReceipt (Signed)
open PayloadBinding (parts)
open CallBinding (make)
open CallFrame (executable)
open IdSyntax (Profile)

variable {n m : Nat} {p : Profile} {chain : UInt16} {t u : Ticket} {vs ws : Values} {c c' : Context}
  {d : Delivery c} {e : Delivery c'} {a b : Binding} {op : Ledger.Op n} {step : Ledger.Op m}
  {ρ : Resolution n} {σ : Resolution m} {image file fee cost j k : Bytes} {args other : Option Bytes}
  {sig token : String}

structure Same (d : Delivery c) (t : Ticket) (e : Delivery c') (u : Ticket) : Prop where
  network : t.request.network = u.request.network
  account : AccountHeader.identifier c.pk.val = AccountHeader.identifier c'.pk.val
  address : t.address = u.address
  code : d.prep.stable.code.codeHash = e.prep.stable.code.codeHash
  method : t.method = u.method
  arguments : t.args.Perm u.args
  created : d.prep.stable.created = e.prep.stable.created
  gas : d.prep.stable.gas = e.prep.stable.gas
  charges : PayloadFee.rows d.prep.stable.fee = PayloadFee.rows e.prep.stable.fee

theorem metadata {x : CallFrame.Call} {xs ys : AssetPayload.Fields}
    (one : ArgumentObject.Good xs) (two : ArgumentObject.Good ys) (perm : xs.Perm ys) :
    PayloadMetadata.build x xs = PayloadMetadata.build x ys := by
  have eq := (ArgumentObject.canonical one two).mpr perm
  have empty : xs.isEmpty = ys.isEmpty := by
    have len := perm.length_eq
    cases xs <;> cases ys <;> simp_all only [List.isEmpty_nil,List.isEmpty_cons,List.length_nil,
      List.length_cons,Nat.succ_ne_zero,Ne.symm (Nat.succ_ne_zero _)]
  rw [PayloadMetadata.build,PayloadMetadata.build,PayloadMetadata.entries,PayloadMetadata.entries,empty,eq]

theorem payload (first : Bound d ρ t vs a op) (one : Signed p chain d t vs sig image args fee)
    (second : Bound e σ u ws b step) (two : Signed p chain e u ws token file other cost)
    (schema : t.signature.params = u.signature.params) :
    d.exchange.draft.payload = e.exchange.draft.payload ↔ Same d t e u := by
  have calls := CallDisclosure.exact first one.linked.approved second two.linked.approved schema
  constructor
  · intro eq
    have h := PayloadDisclosure.restored one
    rw [eq,PayloadDisclosure.restored two] at h
    obtain ⟨address,code,method,fields⟩ := calls.mp (congrArg CallPayload.Parts.call h.symm)
    obtain ⟨_,net,_,created,_,gas,charges⟩ := PayloadDisclosure.same one two eq
    exact ⟨net,congrArg CallPayload.Parts.authority h.symm,address,code,method,fields,created,gas,charges⟩
  · intro ok
    have call := calls.mpr ⟨ok.address,ok.code,ok.method,ok.arguments⟩
    have read := one.linked.approved.read
    rw [call,two.linked.approved.read] at read
    have matched := (Option.some.inj read).symm
    have paid := (QuoteTerms.same one.linked.payment two.linked.payment).mpr ⟨ok.gas,ok.charges⟩
    have net := one.network.1.trans (ok.network.trans two.network.1.symm)
    have ttl := one.ttl.1.trans two.ttl.1.symm
    have data := metadata (x := make u file other) first.verified.inputs.check.good
      second.verified.inputs.check.good ok.arguments
    rw [← one.linked.submitted,← two.linked.submitted]
    apply congrArg CallPayload.bare
    unfold parts
    dsimp only [parts] at net ttl ⊢
    rw [net,ok.account,ok.created,matched,ttl,paid,data]

theorem frame (first : Bound d ρ t vs a op) (one : Signed p chain d t vs sig image args fee)
    (second : Bound e σ u ws b step) (two : Signed p chain e u ws token file other cost)
    (schema : t.signature.params = u.signature.params)
    (left : j.length = d.exchange.size) (right : k.length = e.exchange.size) :
    IntentHandoff.frame j d.sent.call.payload64 = IntentHandoff.frame k e.sent.call.payload64 ↔
      j = k ∧ Same d t e u := by
  have fits {r : Context} (x : Delivery r) (json : Bytes) (len : json.length = x.exchange.size) :
      IntentFrame.Fits json x.exchange.draft.payload :=
    ⟨len ▸ x.exchange.checked.1,x.exchange.checked.2.2⟩
  have frameOf {r : Context} (x : Delivery r) (json : Bytes) (len : json.length = x.exchange.size) :
      IntentHandoff.frame json x.sent.call.payload64 =
        some (IntentFrame.encode json x.exchange.draft.payload) := by
    rw [← x.exchange.payload_eq]
    exact (IntentHandoff.wire x.sent len).1
  rw [frameOf d j left,frameOf e k right,Option.some.injEq,
    IntentFrame.unique (fits d _ left) (fits e _ right),payload first one second two schema]

end SoraSwap.IntentDisclosure

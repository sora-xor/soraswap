/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionPrivacy
import SoraSwap.RejectionSequence

/-! Direct External transactions only. The public transaction identifier
covers the bare intent in its entrypoint domain. Billing uses the framed
payload and bare witness. Supply the two codecs independently. The
runtime root selection determines whether the instruction cap applies. -/
namespace SoraSwap.RejectionBinding

open SigningFiles (Bytes)
open SigningBoundary (Seed)
open RejectionDelivery (Observation Bound Linked)
open RejectionOutput (Report)
open RejectionSequence (Row)
open FeeDelivery (Frame metered width)
open CallPayload (transactionId)
open BrowserSubmission (Delivery)
open ManifestFees (Intent total)

structure External where
  raw : Bytes
  frame : Frame
  network : Bytes
  authority : Bytes
  controller : Bytes
  intent : Intent
  pricesLimit : Bool

def limit (x : External) :=
  if x.pricesLimit then some (x.intent.gas.getD 0) else none

variable {n : Nat} {z : Observation n} {y : Report n} {x : External}

def check (z : Observation n) (x : External) :=
  let id := transactionId x.raw
  z.attempt.signed && z.source.owner.tx == id && z.source.call == id &&
  z.source.entry == id && z.source.owner.network == x.network &&
  z.source.authority == x.authority && z.publicController == x.controller &&
  z.source.intent == x.intent && z.cap == limit x &&
  z.source.bytes == metered x.frame && decide (metered x.frame ≤ FeeSchedule.max64)

structure Matches (z : Observation n) (x : External) : Prop where
  signed : z.attempt.signed
  tx : z.source.owner.tx = transactionId x.raw
  call : z.source.call = transactionId x.raw
  entry : z.source.entry = transactionId x.raw
  network : z.source.owner.network = x.network
  who : z.source.authority = x.authority
  controller : z.publicController = x.controller
  intent : z.source.intent = x.intent
  cap : z.cap = limit x
  bytes : z.source.bytes = metered x.frame
  fits : width x.frame

theorem exact : check z x = true ↔ Matches z x := by
  simp [check,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

def BoundTo (z : Observation n) (y : Report n) (x : External) := Bound z y ∧ Matches z x

theorem receipt (ok : BoundTo z y x) {v : RejectionReceipt.Receipt}
    (someFee : y.output.receipt = some v) :
    v.entry = transactionId x.raw ∧ v.bytes = x.frame.payload.length + x.frame.witness.length ∧
    v.payer = .account x.authority ∧
    FeeLimits.covers x.intent.limits ⟨.nexus,v.asset,v.value⟩ = true ∧
    v.space = z.source.owner.space ∧ v.lane = z.source.owner.lane ∧
    v.rates = z.source.rates ∧ v.gas = ((RejectionMeter.direct z.trace).map RejectionMeter.charge).sum +
      z.attempt.recordGas := by
  obtain ⟨p,paid,valid,space,lane,rates,gas,_⟩ := RejectionDelivery.retained ok.1 someFee
  obtain ⟨_,id,_,_,_,_,_,_,_,payer,_,limit,bytes,_⟩ := valid
  rw [ok.2.intent] at limit
  rw [ok.2.who] at payer
  exact ⟨id.trans ok.2.entry,bytes.trans ok.2.bytes,payer,limit,space,lane,rates,
    gas.trans (RejectionDelivery.credential ok.1 paid).2.2.2.1⟩

theorem restored (ok : BoundTo z y x) {recd : RejectionMeter.Record}
    (kept : y.controller = some recd) :
    recd.authority = x.authority ∧ recd.controller = x.controller := by
  obtain ⟨id,key⟩ := RejectionPrivacy.authorized ok.1 kept
  exact ⟨id.trans ok.2.who,key.trans ok.2.controller⟩

variable {c : SignedCalls.Context} {profile : IdSyntax.Profile} {chain : UInt16}
    {d : Delivery c} {t : AssetIntent.Ticket} {vs : AssetValues.Values}
    {sig : String} {image fee : Bytes} {args : Option Bytes} {flag : Bool}
    {ch : FeeDelivery.CallHost}

def browser (ch : FeeDelivery.CallHost) (d : Delivery c) (flag : Bool) : External :=
  ⟨d.exchange.draft.payload,ch.frame d.exchange.draft.payload (EdPublic.derive c.sk),
    (CallPayload.restore d.exchange.draft.payload).network,FeeDelivery.authority d,
    (EdPublic.derive c.sk).val,FeeBrowser.decoded d.exchange.draft.payload,flag⟩

theorem approved (signed : PayloadReceipt.Signed profile chain d t vs sig image args fee)
    (ok : Linked z y) (matched : check z (browser ch d flag)) :
    BoundTo z y (browser ch d flag) ∧
    z.source.owner.tx = transactionId d.exchange.localPayload ∧
    z.source.owner.network = t.request.network ∧
    z.source.authority = AccountHeader.identifier (EdPublic.derive c.sk).val ∧
    z.source.intent.limits = FeeBrowser.limits d.prep.stable.fee ∧
    z.cap = (if flag then some d.prep.stable.gas else none) ∧
    z.source.bytes = metered (ch.frame d.exchange.localPayload (EdPublic.derive c.sk)) := by
  have same := exact.mp matched
  obtain ⟨bound,id,_,limits,_⟩ := RejectionDelivery.browser signed ok same.who same.intent
  have raw := signed.linked.submitted.symm.trans signed.linked.localBytes
  refine ⟨⟨bound,same⟩,same.tx.trans (congrArg transactionId raw),?_,id,limits,?_,?_⟩
  · rw [same.network,browser,← signed.linked.submitted,CallPayload.recovered signed.linked.fits]
    exact signed.network.1
  · rw [same.cap,limit,browser,(FeeBrowser.recover signed).1]; rfl
  · rw [same.bytes,browser,raw]

variable {tools : ManifestSigning.Tools} {j : ManifestSigning.Job} {post : ManifestSigning.Post}
    {q : ManifestFees.Quote} {a : KeyCustody.Staged} {k : Seed} {o : ManifestReceipt.Output}
    {ph : FeeDelivery.PinHost} {encode : ManifestSigning.Payload → Bytes}

def registration (ph : FeeDelivery.PinHost) (encode : ManifestSigning.Payload → Bytes)
    (post : ManifestSigning.Post) (flag : Bool) : External :=
  ⟨encode post.payload,ph.frame post.payload post.witness,post.payload.registration.network.bytes,
    post.payload.registration.authority,post.witness.val,post.payload.fee,flag⟩

theorem publisher (link : ManifestReceipt.Linked tools j q post k a o) (ok : Linked z y)
    (matched : check z (registration ph encode post flag)) :
    BoundTo z y (registration ph encode post flag) ∧ ManifestReceipt.Protected k o ∧
    ManifestSigning.Bound tools j.pin k ∧
    z.source.owner.tx = transactionId (encode ⟨j.pin,q.intent⟩) ∧
    z.source.authority = j.pin.authority ∧ z.publicController = (tools.derive k).val ∧
    z.source.intent.limits = q.components ∧
    z.source.bytes = metered (ph.frame ⟨j.pin,q.intent⟩ (tools.derive k)) := by
  have same := exact.mp matched
  obtain ⟨guarded,who,bound,_⟩ := RejectionPrivacy.custody link ok same.who same.intent same.controller
  refine ⟨⟨bound,same⟩,guarded,who,?_⟩
  rw [same.tx,same.who,same.controller,same.intent,same.bytes,registration,link.payload,link.witness]
  exact ⟨rfl,rfl,rfl,congrArg Intent.limits link.exactFees.1,rfl⟩

/-- The signing evidence for an item can come from either submission path. -/
inductive Signed : External → Prop
  | call {c : SignedCalls.Context} {profile : IdSyntax.Profile} {chain : UInt16}
      {d : Delivery c} {t : AssetIntent.Ticket} {vs : AssetValues.Values}
      {sig : String} {image fee : Bytes} {args : Option Bytes}
      (ch : FeeDelivery.CallHost) (flag : Bool) :
      PayloadReceipt.Signed profile chain d t vs sig image args fee → Signed (browser ch d flag)
  | pin {tools : ManifestSigning.Tools} {j : ManifestSigning.Job} {post : ManifestSigning.Post}
      {q : ManifestFees.Quote} {a : KeyCustody.Staged} {k : Seed} {o : ManifestReceipt.Output}
      (ph : FeeDelivery.PinHost) (encode : ManifestSigning.Payload → Bytes) (flag : Bool) :
      ManifestReceipt.Linked tools j q post k a o → Signed (registration ph encode post flag)

def Authorized (r : Row n) (x : External) := Signed x ∧ check r.input x

def ceiling (who asset : Bytes) (x : External) :=
  if x.authority = who then total asset x.intent.limits else 0

theorem bound (signed : Signed x) (ok : Linked z y) (matched : check z x) :
    BoundTo z y x := by
  cases signed with
  | call _ _ proof => exact (approved proof ok matched).1
  | pin _ _ _ proof => exact (publisher proof ok matched).1

theorem external_limit {r : Row n} (ok : Authorized r x) (who asset : Bytes) :
    RejectionSequence.cap who asset r ≤ ceiling who asset x := by
  have linked := exact.mp ok.2
  simp only [RejectionSequence.cap,ceiling,linked.who,linked.intent]
  split <;> simp_all

inductive SignedRows : List (Row n) → List External → Prop
  | nil : SignedRows [] []
  | cons {r x rs xs} : Authorized r x → SignedRows rs xs → SignedRows (r :: rs) (x :: xs)

variable {rs : List (Row n)} {xs : List External}

theorem length (ok : SignedRows rs xs) : rs.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem slot {i : Nat} {r : Row n} (ok : SignedRows rs xs)
    (pos : rs[i]? = some r) : ∃ x, xs[i]? = some x ∧ Authorized r x := by
  induction ok generalizing i with
  | nil => simp at pos
  | cons h _ ih =>
    cases i with
    | zero => simp at pos; subst r; exact ⟨_,rfl,h⟩
    | succ i => exact ih (i := i) pos

theorem aggregate (ok : SignedRows rs xs) (who asset : Bytes) :
    (rs.map (RejectionSequence.cap who asset)).sum ≤ (xs.map (ceiling who asset)).sum := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add (external_limit h who asset) ih

theorem evidence {l : FeeLedger.Layout n} {f g : RejectionSequence.Plan} {s t : Ledger.State n}
    {i : Nat} {r : Row n} (ok : RejectionSequence.Chain l f s rs g t)
    (signed : SignedRows rs xs) (pos : rs[i]? = some r) :
    ∃ x, xs[i]? = some x ∧ Signed x ∧ BoundTo r.input r.result x ∧
      f (RejectionSequence.position r) = some r.input.source ∧
      g (RejectionSequence.position r) = none := by
  obtain ⟨x,slot,auth,matched⟩ := slot signed pos
  have mem := List.mem_of_getElem? pos
  have h : Bound r.input r.result := by
    clear signed pos slot
    induction ok with
    | nil => contradiction
    | next h _ ih =>
      rcases List.mem_cons.mp mem with eq | later
      · subst r; exact h.linked
      · exact ih later
  refine ⟨x,slot,auth,⟨h,exact.mp matched⟩,RejectionSequence.admitted ok mem,?_⟩
  rw [RejectionSequence.consumed ok,ite_eq_left (List.mem_map_of_mem mem)]

theorem different {x' : External} (h : check z x)
    (bad : transactionId x.raw ≠ transactionId x'.raw ∨
      metered x.frame ≠ metered x'.frame ∨ x.controller ≠ x'.controller ∨
      x.intent ≠ x'.intent ∨ x.authority ≠ x'.authority ∨ x.network ≠ x'.network) :
    check z x' = false := by
  apply Bool.eq_false_iff.mpr
  intro same
  have a := exact.mp h
  have b := exact.mp same
  grind [Matches]

end SoraSwap.RejectionBinding

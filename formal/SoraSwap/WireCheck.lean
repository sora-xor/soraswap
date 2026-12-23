/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WireOrigin
import SoraSwap.WireSpelling

/-! Check the public signing inputs against the request in a batch tag.
No private key, password, keystore or signing tool enters the verifier. -/
namespace SoraSwap.WireCheck
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CanonicalRequest (Request Accepted signed)
open RequestSigning.Projection (Network Headers)
open Authority.Projection (authority)
open AccountHeader (identifier)
open I105Readings.Projection (decode resolve)
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open SignatureEncoding (encode)
open DetachedSigning.Projection (digest)

structure View where
  network : String
  account : String
  address : String
  entry : String
  payload : Bytes
  headers : Headers

def view {c : SignedCalls.Context} (d : Delivery c) : View :=
  ⟨d.exchange.nativeNetwork,d.exchange.selected,d.prep.stable.target.address,
    d.prep.stable.target.entrypoint,d.sent.exchange.localPayload,d.sent.wire.headers⟩

def network (net : Network) (q : Request) (v : View) :=
  decide (q.network = net.bytes ∧ v.network = RequestSigning.identifier net)

def identity (chain : UInt16) (pk : Seed) (body : Bytes) (v : View) :=
  decide (v.account = authority chain pk ∧
    BodyCodec.decode body "authority" = some v.account ∧
    BodyCodec.decode body "public_key_hex" = some (String.ofList (SigningKeys.digits false pk.val)) ∧
    v.headers.publicKey = encode pk.val ∧
    v.headers.account = AccountHeader.hex (identifier pk.val))

def route (q : Request) (v : View) :=
  decide (q.method = Submission.post ∧ q.path = Submission.callPath ∧ q.pairs = [] ∧
    BodyCodec.decode q.body "contract_address" = some v.address ∧
    BodyCodec.decode q.body "contract_alias" = none ∧
    BodyCodec.decode q.body "entrypoint" = some v.entry ∧
    BodyCodec.decode q.body "transaction_payload_b64" = some (encode v.payload) ∧
    v.headers.timestamp = CanonicalRequest.decimal q.timestamp ∧ v.headers.nonce = q.nonce)

def input (blake sha : Bytes → Bytes) (pk : Seed) (q : Request) (v : View) : EdDelivery.Input :=
  ⟨pk,digest blake v.payload,BodyCodec.decode q.body "signature_b64",signed sha q,v.headers.signature⟩

def check (chain : UInt16) (net : Network) (blake sha : Bytes → Bytes) (pk : Seed)
    (q : Request) (v : View) :=
  network net q v && identity chain pk q.body v && route q v && EdDelivery.check (input blake sha pk q v)

variable {chain other : UInt16} {net next : Network} {blake sha : Bytes → Bytes}
    {pk key : Seed} {q : Request} {v u : View}

theorem accepted :
    check chain net blake sha pk q v = true ↔
    network net q v = true ∧ identity chain pk q.body v = true ∧ route q v = true ∧
    EdDelivery.Correct (input blake sha pk q v) := by
  simp only [check,Bool.and_eq_true,and_assoc,EdDelivery.correct]

theorem parsed (ok : check chain net blake sha pk q v = true) :
    RequestSigning.Projection.network v.network = some net ∧ q.network = net.bytes ∧
    resolve v.account = some (chain,identifier pk.val) ∧
    (∀ d id, decode d v.account = some id ↔ d = chain ∧ id = identifier pk.val) ∧
    v.headers.account = AccountHeader.hex (identifier pk.val) := by
  obtain ⟨network,identity,_,_⟩ := accepted.mp ok
  obtain ⟨bytes,name⟩ := of_decide_eq_true network
  obtain ⟨account,_,_,_,header⟩ := of_decide_eq_true identity
  rw [account]
  exact ⟨RequestSigning.network_iff.mpr name,bytes,WireAuthority.resolved _ _,
    (WireAuthority.canonical _ _).2,header⟩

theorem unique (ok : check chain net blake sha pk q v = true)
    (again : check other next blake sha key q u = true) :
    chain = other ∧ net = next ∧ pk = key ∧ v.network = u.network ∧
    v.account = u.account ∧ v.address = u.address ∧ v.entry = u.entry ∧ v.payload = u.payload ∧
    v.headers.publicKey = u.headers.publicKey ∧ v.headers.account = u.headers.account ∧
    v.headers.timestamp = u.headers.timestamp ∧ v.headers.nonce = u.headers.nonce := by
  obtain ⟨a,b,c,_⟩ := accepted.mp ok
  obtain ⟨x,y,z,_⟩ := accepted.mp again
  obtain ⟨an,al⟩ := of_decide_eq_true a
  obtain ⟨xn,xl⟩ := of_decide_eq_true x
  obtain ⟨_,ab,ap,ak,ah⟩ := of_decide_eq_true b
  obtain ⟨_,yb,yp,yk,yh⟩ := of_decide_eq_true y
  obtain ⟨_,_,_,ca,_,ce,cp,ct,cn⟩ := of_decide_eq_true c
  obtain ⟨_,_,_,za,_,ze,zp,zt,zn⟩ := of_decide_eq_true z
  have accounts := Option.some.inj (ab.symm.trans yb)
  have both := (parsed ok).2.2.1
  rw [accounts,(parsed again).2.2.1] at both
  have keys : pk = key := by
    have same := congrArg (fun t => SigningKeys.Projection.decode t.toList)
      (Option.some.inj (ap.symm.trans yp))
    simp only [String.toList_ofList,
      (SigningKeys.decode_digits false _).1,Option.some.injEq] at same
    exact Subtype.ext same
  have nets := WireNetwork.same (an.symm.trans xn)
  subst next key
  exact ⟨(Prod.mk.inj (Option.some.inj both)).1.symm,rfl,rfl,al.trans xl.symm,accounts,
    Option.some.inj (ca.symm.trans za),Option.some.inj (ce.symm.trans ze),
    SignatureEncoding.encode_injective (Option.some.inj (cp.symm.trans zp)),
    ak.trans yk.symm,ah.trans yh.symm,ct.trans zt.symm,cn.trans zn.symm⟩

end SoraSwap.WireCheck

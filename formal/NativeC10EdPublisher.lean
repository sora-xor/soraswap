/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Archive
import SoraSwap.EdVerify

/-!
An optional local check of the published Ed25519 attestation, in addition
to the external verifier. Both receive exactly the same public key payload,
complete canonical frame and signature. No equivalence of verifiers is
assumed. The account and membership records remain historical inputs.
-/
namespace SoraSwap.NativeC10EdPublisher
open SigningFiles (Bytes)
open CodeC10Policy (Loaded)
open NativeOwnerRules (Encoding)
open NativeC10Controller (History Public tagged decode policy Evidence Authorized)
open NativeC10ControllerPrivacy (Same Agree)
open NativeC10Manifest (Key Manifest)
open NativeC10Publisher (Published trust)
open NativeC10Registry (Context State)
open NativeC10Provenance (Seal)
open NativeC10Archive (SignedAt)

def localCheck (raw msg sig : Bytes) : Bool :=
  if size : raw.length = 32 then EdVerify.check ⟨raw,size⟩ msg sig else false

/-- Opt in by supplying this history at the existing controller boundary. -/
def both (h : History) : History :=
  {h with verifyEd := fun raw msg sig => h.verifyEd raw msg sig && localCheck raw msg sig}

def extra (m : Manifest) : Bool :=
  m.provenance.any fun att => (decode att.key).any fun pk =>
    EdVerify.check pk m.body.complete att.signature

variable {a b h : History} {k : Key} {m : Manifest} {pk : Public} {msg sig : Bytes}
  {files : List Loaded} {codes : List Nat} {enc : Encoding}

theorem checked :
    (both h).verifyEd pk.val msg sig = true ↔
      h.verifyEd pk.val msg sig = true ∧ EdVerify.Verified pk msg sig := by
  simp [both,localCheck,pk.property,EdVerify.correct]

theorem selected (hit : m.provenance = some ⟨tagged pk,sig⟩) :
    extra m = true ↔ EdVerify.Verified pk m.body.complete sig := by
  have read : decode (tagged pk) = some pk := NativeC10Controller.decoded.mpr rfl
  simp only [extra,hit,Option.any_some,read,EdVerify.correct]

theorem evidence : Evidence (both h) k m ↔ Evidence h k m ∧ extra m = true := by
  constructor
  · intro proof
    obtain ⟨id,key,raw,account,valid,att,size,pass,auth⟩ := proof.issued
    obtain ⟨original,localOK⟩ := checked.mp pass
    exact ⟨⟨id,key,raw,account,valid,att,size,original,auth⟩,(selected att).mpr localOK⟩
  · rintro ⟨proof,pass⟩
    obtain ⟨id,key,raw,account,valid,att,size,original,auth⟩ := proof.issued
    exact ⟨id,key,raw,account,valid,att,size,checked.mpr ⟨original,(selected att).mp pass⟩,auth⟩

/-- Requiring the extra check can never turn an external refusal into acceptance. -/
theorem verify (ok : CodeC10Registry.Verified files codes) :
    NativeC10Manifest.verify (trust files codes (policy enc (both h))) k m =
      (NativeC10Manifest.verify (trust files codes (policy enc h)) k m && extra m) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,NativeC10Controller.verify ok,
    NativeC10Controller.verify ok,evidence,and_assoc]
  rfl

/-- The original membership answers suffice. No agreement on verification
results for any other public key, message or signature is required. -/
theorem same (fixed : Same a b k m) : Same (both a) (both b) k m := by
  refine ⟨fixed.account,?_,fixed.allowed⟩
  intro key raw att size
  simp only [both,fixed.signer key raw att size]

theorem independent (ok : CodeC10Registry.Verified files codes)
    (fixed : Same a b k m) (limit : a.limit = b.limit) :
    NativeC10Manifest.verify (trust files codes (policy enc (both a))) k m =
    NativeC10Manifest.verify (trust files codes (policy enc (both b))) k m := by
  exact (same fixed).signature ok limit

variable {ctx : Context} {st opening prior next : State} {x : NativeC10Identity.Snapshot}
  {j : UInt64} {f : Loaded} {messages : List Bytes}

theorem agree (fixed : Agree a b ctx st) : Agree (both a) (both b) ctx st := by
  exact ⟨fixed.profile,fixed.cap,fun name d found code record read =>
    same (fixed.resolved name d found code record read)⟩

/-- Preserve the underlying publisher's complete seal, including its
selector, stored program and ledger registration. -/
theorem original (proof : Seal (policy enc (both h)) files ctx st x j f m) :
    Seal (policy enc h) files ctx st x j f m := by
  obtain ⟨t,pre,row,post,published,parts⟩ := proof.method
  obtain ⟨who,att,id,selectedKey,pass,permit⟩ := published.evidence
  obtain ⟨key,tag,size,pass⟩ := NativeC10Controller.checked.mp pass
  have decision : (policy enc h).verify att.key m.body.complete att.signature = true :=
    NativeC10Controller.checked.mpr ⟨key,tag,size,(checked.mp pass).1⟩
  have base : Published (policy enc h) ⟨j,x.code⟩ m f t :=
    ⟨⟨who,att,id,selectedKey,decision,permit⟩,published.image,published.fields,published.payload⟩
  exact ⟨proof.address,proof.file,proof.stored,proof.registered,t,pre,row,post,base,parts⟩

structure Confirmed (h : History) (k : Key) (m : Manifest) (message : Bytes) : Prop where
  bytes : m.body.complete = message
  external : Evidence h k m
  attested : ∃ id pk sig, h.account k = some id ∧ I105.Projection.valid id = true ∧
    m.provenance = some ⟨tagged pk,sig⟩ ∧ Authorized h k id pk ∧
    h.verifyEd pk.val message sig = true ∧ EdVerify.Verified pk message sig

theorem confirmed (proof : Evidence (both h) k m) (bytes : m.body.complete = msg) :
    Confirmed h k m msg := by
  obtain ⟨id,key,raw,account,valid,att,_,pass,auth⟩ := proof.issued
  subst msg
  exact ⟨rfl,(evidence.mp proof).1,id,key,raw,account,valid,att,auth,checked.mp pass⟩

/-- All three observations refer to the same frame at the image index.
Each manifest has its own attestation, even when the signer changes. -/
theorem signedAt (proof : SignedAt (both h) files codes messages enc ctx opening prior next x f) :
    SignedAt h files codes messages enc ctx opening prior next x f ∧
    ∃ (index : Nat) (space : UInt64) (message : Bytes) (first before after : Manifest),
      files[index]? = some f ∧ codes[index]? = some x.code ∧ messages[index]? = some message ∧
      Seal (policy enc h) files ctx opening x space f first ∧
      Seal (policy enc h) files ctx prior x space f before ∧
      Seal (policy enc h) files ctx next x space f after ∧
      Confirmed h ⟨space,x.code⟩ first message ∧ Confirmed h ⟨space,x.code⟩ before message ∧
      Confirmed h ⟨space,x.code⟩ after message := by
  obtain ⟨index,space,first,before,after,file,code,message,initial,left,right,one,two,a,b,c⟩ := proof
  have start := confirmed a rfl
  have pre := confirmed b (congrArg NativeC10Manifest.Body.complete one.symm)
  have post := confirmed c (congrArg NativeC10Manifest.Body.complete (one.trans two).symm)
  exact ⟨⟨index,space,first,before,after,file,code,message,original initial,original left,
      original right,one,two,start.external,pre.external,post.external⟩,
    index,space,first.body.complete,first,before,after,file,code,message,
    original initial,original left,original right,start,pre,post⟩

end SoraSwap.NativeC10EdPublisher

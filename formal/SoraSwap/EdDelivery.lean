/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdResponse

/-!
A separate verification gate uses only the expected public key,
messages and encoded signatures. Include both browser deliveries
and directly recorded detached submissions in other traffic.
-/
namespace SoraSwap.EdDelivery
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SignedCalls (Context Sent)
open SignerTimeline (Population Event)
open SignatureEncoding (candidate encode)
open DetachedSigning.Projection (digest)
open CanonicalRequest (signed)
open EdVerify (Verified)
open EdPublic (derive)
open SigningResult.Projection (RunTool publicDer)

structure Input where
  pk : Seed
  inner : Bytes
  body : Option String
  outer : Bytes
  header : String

variable {c : Context} {p : Population} {es fs : List (Event p)} {j : Nat}

def project (s : Sent c) : Input :=
  ⟨c.pk,digest c.blake s.exchange.localPayload,c.fields s.req.body "signature_b64",
    signed c.sha s.req,s.wire.headers.signature⟩

def verify (pk : Seed) (message : Bytes) (text : String) : Bool :=
  (candidate text).any (EdVerify.check pk message)

def check (i : Input) :=
  i.body.any (verify i.pk i.inner) && verify i.pk i.outer i.header

def view : Event p → Option Input
  | .send _ (.browser d) => some (project d.sent)
  | .send _ (.other (.call s)) => some (project s)
  | _ => none

def accept (es : List (Event p)) := (es.filterMap view).all check

def Evidence (pk : Seed) (message : Bytes) (text : String) :=
  ∃ raw, text = encode raw ∧ Verified pk message raw

def Correct (i : Input) :=
  (∃ sig, i.body = some sig ∧ Evidence i.pk i.inner sig) ∧ Evidence i.pk i.outer i.header

theorem verify_iff {pk : Seed} {msg : Bytes} {sig : String} :
    verify pk msg sig = true ↔ Evidence pk msg sig := by
  simp only [verify,Option.any_eq_true,SignatureEncoding.candidate_iff,EdVerify.correct]
  exact ⟨fun ⟨raw,⟨_,eq⟩,proof⟩ => ⟨raw,eq,proof⟩,
    fun ⟨raw,eq,proof⟩ => ⟨raw,⟨proof.1,eq⟩,proof⟩⟩

theorem correct {i : Input} : check i = true ↔ Correct i := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,verify_iff,Correct]

theorem accepted : accept es = true ↔ ∀ e ∈ es, ∀ i, view e = some i → Correct i := by
  rw [accept,List.all_eq_true]
  constructor
  · exact fun ok e mem i eq => correct.mp (ok i (List.mem_filterMap.mpr ⟨e,mem,eq⟩))
  · intro ok i hit
    obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp hit
    exact correct.mpr (ok e mem i eq)

theorem append : accept (es ++ fs) = (accept es && accept fs) := by
  simp only [accept,List.filterMap_append,List.all_append]

theorem persists (bad : accept es = false) : accept (es ++ fs) = false := by
  rw [append,bad,Bool.false_and]

theorem public_only {q : Population} {ys : List (Event q)}
    (same : es.filterMap view = ys.filterMap view) : accept es = accept ys := by
  rw [accept,accept,same]

def Checked (tool : RunTool) (sk pk : Seed) (msg : Bytes) (sig : String) :=
  ∃ raw err out status, tool [SigningBoundary.der sk,msg] = .exited 0 raw err ∧
    candidate sig = some raw ∧ tool [publicDer pk,msg,raw] = .exited 0 out status ∧
    Verified pk msg raw ∧
    ∀ other, Verified pk msg other → other.take 32 = raw.take 32 → other = raw

theorem attest {tool : RunTool} {sk pk : Seed} {msg : Bytes} {sig : String}
    (run : DetachedSigning.Attested tool sk pk msg sig) (ok : Evidence pk msg sig) :
    Checked tool sk pk msg sig := by
  obtain ⟨raw,err,out,status,sign,text,done⟩ := run
  obtain ⟨bs,eq,proof⟩ := ok
  have same := SignatureEncoding.candidate_iff.mpr ⟨proof.1,eq⟩
  obtain rfl := Option.some.inj (same.symm.trans text)
  exact ⟨_,err,out,status,sign,text,done,proof,fun _ other => EdResponse.fixed other proof⟩

structure Bound (s : Sent c) (sig : String) : Prop where
  confirmed : CredentialBinding.Confirmed derive s sig
  inner : Checked s.tx c.sk (derive c.sk) (digest c.blake s.exchange.localPayload) sig
  outer : Checked s.http c.sk (derive c.sk) (signed c.sha s.req) s.wire.headers.signature

theorem bound {s : Sent c} {sig : String}
    (known : CredentialBinding.Confirmed derive s sig) (ok : Correct (project s)) :
    Bound s sig := by
  obtain ⟨⟨text,field,a⟩,b⟩ := ok
  have same := Option.some.inj (field.symm.trans known.field)
  subst text
  dsimp only [project] at a b
  rw [known.profile] at a b
  exact ⟨known,attest known.inner a,attest known.outer b⟩

theorem browser {d : BrowserSubmission.Delivery (p.context j)}
    (ok : accept es = true) (mem : Event.send j (.browser d) ∈ es)
    {sig : String} (known : CredentialBinding.Confirmed derive d.sent sig) :
    Bound d.sent sig :=
  bound known (accepted.mp ok _ mem _ rfl)

end SoraSwap.EdDelivery

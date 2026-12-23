/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentCheck
import SoraSwap.DeploymentIntent
import SoraSwap.SignerTimeline

/-! The check runs on original call fields and recorded verifier comparisons.
A successful submission carries the same payload in the signed HTTP body.
The browser also has the stable preparation digest and code hash. -/
namespace SoraSwap.ArgumentDelivery

open ArgumentCheck (Input check)
open ArgumentObject (read Good bytes)
open ArgumentHash (text digest)
open AssetPayload (Fields)
open SignedCalls (Context Sent)
open SignerTimeline (Population Event)
open BrowserSubmission (Delivery)

variable {c : Context} {p : Population} {es fs : List (Event p)} {j : Nat}
  {s : Sent c} {d : Delivery c} {ps : Fields}

def project (s : Sent c) (stable : Option String) : Input :=
  ⟨s.call.original "payload",s.exchange.canonical,s.exchange.arguments,stable⟩

def prepared (d : Delivery c) := project d.sent (some d.prep.stable.payloadDigest)

def browser (d : Delivery c) :=
  check (prepared d) && decide (d.exchange.code = d.prep.stable.code.codeHash)

theorem original (s : Sent c) : c.fields s.req.body "payload" = s.call.original "payload" := by
  obtain ⟨_,evidence⟩ := s.evidence
  obtain ⟨_,_,_,_,_,_,_,link⟩ := DetachedSigning.linked s.ok
  rw [evidence.body,link.original "payload" (by decide)]

structure SentArgs (s : Sent c) (stable : Option String) (ps : Fields) : Prop where
  check : ArgumentCheck.Bound (project s stable) ps
  wire : AssetPayload.encode ps = c.fields s.req.body "payload"
  read : ArgumentObject.read (c.fields s.req.body "payload") = some ps
  localDigest : text (bytes ps) = s.exchange.canonical
  receipt : text (bytes ps) = s.exchange.arguments

theorem direct {stable : Option String} (yes : check (project s stable) = true) :
    ∃ ps, SentArgs s stable ps := by
  obtain ⟨ps,ok⟩ := ArgumentCheck.correct.mp yes
  refine ⟨ps,ok,?_,?_,ok.inputs.2.1,ok.inputs.2.2.1⟩
  · rw [original]; exact ok.supplied
  · rw [original]; exact ok.inputs.1

structure Approved (d : Delivery c) (ps : Fields) : Prop where
  inputs : SentArgs d.sent (some d.prep.stable.payloadDigest) ps
  supplied : AssetPayload.encode ps = d.prep.payload
  stable : text (bytes ps) = d.prep.stable.payloadDigest
  code : d.exchange.code = d.prep.stable.code.codeHash
  artifact : d.exchange.artifact = d.prep.stable.code.codeHash

theorem approved : browser d = true ↔ ∃ ps, Approved d ps := by
  rw [browser,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨yes,code⟩
    obtain ⟨ps,proof⟩ := direct yes
    obtain ⟨_,ev⟩ := d.sent.evidence
    have stable := proof.check.quote d.prep.stable.payloadDigest rfl
    exact ⟨ps,proof,proof.check.supplied,proof.receipt.trans stable.symm,code,
      ev.intent.1.symm.trans code⟩
  · rintro ⟨ps,ok⟩
    exact ⟨ArgumentCheck.correct.mpr ⟨ps,ok.inputs.check⟩,ok.code⟩

theorem Approved.unique {qs : Fields} (x : Approved d ps) (y : Approved d qs) : ps = qs :=
  x.inputs.check.unique y.inputs.check

theorem Approved.ticket {entries signatures network users t}
    (abi : AssetABI.Complete entries signatures) (valid : AssetIntent.Valid network users signatures t)
    (encoded : AssetPayload.encode t.args = d.prep.payload) (yes : browser d = true) :
    Approved d t.args := by
  obtain ⟨qs,ok⟩ := approved.mp yes
  have good := (ArgumentObject.ticket abi valid).1
  have parsed := ArgumentObject.read_iff.mpr ⟨good,encoded⟩
  have eq : read d.prep.payload = some qs := ok.inputs.check.inputs.1
  cases Option.some.inj (eq.symm.trans parsed)
  exact ok

/-- The comparison omits separate credential, signer and header fields.
    The payload itself can contain account names or other private text. -/
def view : Event p → Option (Input × Bool)
  | .send _ (.browser d) => some (prepared d,decide (d.exchange.code = d.prep.stable.code.codeHash))
  | .send _ (.other (.call s)) => some (project s none,true)
  | _ => none

def accept (es : List (Event p)) :=
  (es.filterMap view).all fun row => check row.1 && row.2

def All (es : List (Event p)) :=
  (∀ j d, Event.send j (.browser d) ∈ es → ∃ ps, Approved d ps) ∧
  ∀ j s, Event.send j (.other (.call s)) ∈ es → ∃ ps, SentArgs s none ps

theorem checked (yes : accept es = true) :
    ∀ e ∈ es, ∀ row, view e = some row → (check row.1 && row.2) = true := by
  intro e mem row eq
  exact List.all_eq_true.mp yes _ (List.mem_filterMap.mpr ⟨_,mem,eq⟩)

theorem browser_ok {d : Delivery (p.context j)} (yes : accept es = true)
    (mem : Event.send j (.browser d) ∈ es) : browser d = true :=
  checked yes _ mem (prepared d,decide (d.exchange.code = d.prep.stable.code.codeHash)) rfl

theorem all (yes : accept es = true) : All es := by
  refine ⟨fun j d mem => approved.mp (browser_ok yes mem),?_⟩
  intro j s mem
  exact direct (Bool.and_eq_true_iff.mp (checked yes _ mem (project s none,true) rfl)).1

theorem exact : accept es = true ↔ All es := by
  refine ⟨all,fun ok => List.all_eq_true.mpr ?_⟩
  intro row present
  obtain ⟨e,mem,hit⟩ := List.mem_filterMap.mp present
  cases e with
  | send j sent =>
    cases sent with
    | browser d =>
      change some (prepared d,decide (d.exchange.code = d.prep.stable.code.codeHash)) = some row at hit
      cases Option.some.inj hit
      exact approved.mpr (ok.1 j d mem)
    | other event =>
      cases event with
      | call s =>
        change some (project s none,true) = some row at hit
        cases Option.some.inj hit
        obtain ⟨ps,proof⟩ := ok.2 j s mem
        exact Bool.and_eq_true_iff.mpr ⟨ArgumentCheck.correct.mpr ⟨_,proof.check⟩,rfl⟩
      | other => contradiction
  | _ => contradiction

theorem append : accept (es ++ fs) = (accept es && accept fs) := by
  simp only [accept,List.filterMap_append,List.all_append]

theorem persists (bad : accept es = false) : accept (es ++ fs) = false := by
  rw [append,bad,Bool.false_and]

theorem independent {q : Population} {ys : List (Event q)}
    (same : es.filterMap view = ys.filterMap view) : accept es = accept ys := by
  rw [accept,accept,same]

end SoraSwap.ArgumentDelivery

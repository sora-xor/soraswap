/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10PaymentPrivacy
import SoraSwap.EdDelivery
import SoraSwap.EdHistory

/-!
The private check stays with the signer. A verifier of the two public
signatures sees only the public key, messages and encoded signatures
selected by caller. A trace must be complete for the linkage theorem.
-/
namespace SoraSwap.NativeC10User
open NativeC10Controller (History)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call)
open NativeDirect (Row)
open NativeEffects (trace)
open CodeC10HostQueue (Input)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)
open MultiSigner (journal)

variable {n : Nat}

open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding}
  {chain : UInt16} {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {limit : AssetKey → Nat} {protect : AccountId → Bool} {cs : List Call} {rs : List Row}
  {log : List LedgerEvent} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n Word} {xs : List (Input n)} {captures : List (List Site)}

variable {hist : History} {strict : Bool} {call : MultiSigner.Call n} {a : AssetPermit.Approval n}
  {req : Accepted}

open NativeC10Payment (Receipt)
open NativeOwnerRules (owner)
open EdPublic (derive)
open EdDelivery (check)
open MultiSigner (events)
open SignerTimeline (Population Event)
open CanonicalRequest (signed)

variable {p : Population} {es : List (Event p)} {caller : AccountId} {id : Nat}

def select (enc : Encoding) (caller : AccountId) (e : Event p) :=
  (EdDelivery.view e).filter fun input => decide (owner enc input.pk = caller)

def packets (enc : Encoding) (caller : AccountId) (es : List (Event p)) :=
  es.filterMap (select enc caller)

def verify (data : List EdDelivery.Input) := data.all check

def localCheck (es : List (Event p)) := CredentialBinding.accept derive es

theorem verified : verify (packets enc caller es) = true ↔
    ∀ e ∈ es, ∀ input, EdDelivery.view e = some input → owner enc input.pk = caller →
      EdDelivery.Correct input := by
  simp only [packets,verify,List.all_eq_true,List.mem_filterMap,select,Option.filter_eq_some_iff,
    decide_eq_true_eq,EdDelivery.correct]
  exact ⟨fun all e mem input eq same => all input ⟨e,mem,eq,same⟩,
    fun all input ⟨e,mem,eq,same⟩ => all e mem input eq same⟩

theorem unrelated {e : Event p} {front rest : List (Event p)}
    (different : ∀ input, EdDelivery.view e = some input → owner enc input.pk ≠ caller) :
    packets enc caller (front ++ e :: rest) = packets enc caller (front ++ rest) := by
  have skip : select enc caller e = none := by
    cases eq : EdDelivery.view e with
    | none => simp [select,eq]
    | some a => simp [select,eq,different _ eq]
  simp [packets,skip]

theorem security (ok : localCheck es = true) :
    EdObserver.Protected es ∧
    ∀ j item, CredentialGuard.Contains p CredentialGuard.allUsers item →
      ¬ SharedObserver.Before es j item := by
  have safe := (CredentialBinding.accept_iff.mp ok).1
  exact ⟨EdObserver.secure.mp safe,fun j _ hit => CredentialGuard.hidden safe j hit⟩

theorem browser {delivery : BrowserSubmission.Delivery (p.context id)} {sig : String}
    (auth : localCheck es = true) (signatures : verify (packets enc caller es) = true)
    (mem : Event.send id (.browser delivery) ∈ es) (bound : BrowserSubmission.Bound delivery sig)
    (who : owner enc (p.verification id) = caller) :
    EdDelivery.Bound delivery.sent sig ∧
    EdDelivery.Evidence (p.verification id)
      (DetachedSigning.Projection.digest p.blake delivery.sent.exchange.localPayload) sig ∧
    EdDelivery.Evidence (p.verification id) (signed (p.sha id) delivery.sent.req)
      delivery.sent.wire.headers.signature := by
  have profile := (CredentialBinding.accept_iff.mp auth).2 id (.inl ⟨_,mem⟩)
  have hit := verified.mp signatures _ mem (EdDelivery.project delivery.sent) rfl who
  have pair := EdDelivery.bound (CredentialBinding.confirmed profile bound.evidence) hit
  obtain ⟨text,field,proof⟩ := hit.1
  cases Option.some.inj (field.symm.trans bound.evidence.signature)
  exact ⟨pair,proof,hit.2⟩

structure Attested (i : Invocation) (enc : Encoding) (r : Run n Word) (call : MultiSigner.Call n)
    (a : AssetPermit.Approval n) (req : Accepted) : Prop where
  ownerKey : i.caller = owner enc (r.p.verification a.ticket.key)
  profile : r.p.verification a.ticket.key = derive (r.p.secret a.ticket.key)
  protectedAll : EdObserver.Protected (events r.xs)
  hidden : ∀ j item, CredentialGuard.Contains r.p CredentialGuard.allUsers item →
    ¬ SharedObserver.Before (events r.xs) j item
  release : ∃ front rest delivery sig, r.xs = front ++ .invoke call :: rest ∧
    Event.send a.ticket.key (.browser delivery) ∈ events front ∧
    EdDelivery.project delivery.sent ∈ packets enc i.caller (events r.xs) ∧
    req.val = delivery.sent.req ∧
    WriterBody.prepared r.d.users a.ticket.key delivery.prep = some (WriterBody.input a.ticket) ∧
    BrowserSubmission.Bound delivery sig ∧ EdDelivery.Bound delivery.sent sig ∧
    BodyCodec.decode req.val.body "signature_b64" = some sig ∧
    EdDelivery.Evidence (r.p.verification a.ticket.key)
      (DetachedSigning.Projection.digest r.p.blake delivery.sent.exchange.localPayload) sig ∧
    EdDelivery.Evidence (r.p.verification a.ticket.key)
      (signed (r.p.sha a.ticket.key) req.val) delivery.sent.wire.headers.signature

theorem identity (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (h : Checked files bundle names lit r) :
    i.caller = owner enc (r.p.verification a.ticket.key) := by
  obtain ⟨head,tail,first⟩ := List.exists_cons_of_ne_nil
    (show journal r.s r.xs ≠ [] by
      intro empty
      exact receipt.browser.nonempty (by simp [ops,empty]))
  exact (NativeC10Approval.line h receipt.browser (before := []) (row := head) (after := tail) first).identity

theorem attested (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (h : Checked files bundle names lit r)
    (auth : localCheck (events r.xs) = true)
    (signatures : verify (packets enc i.caller (events r.xs)) = true) :
    Attested i enc r call a req := by
  obtain ⟨front,rest,cut,delivery,sig,seen,request,bound,intent⟩ := receipt.released
  have mem : Event.send a.ticket.key (.browser delivery) ∈ events r.xs := by
    rw [cut,show events (front ++ .invoke call :: rest) = events front ++ events rest by simp [events]]
    exact List.mem_append_left _ seen
  have who := identity receipt h
  have key := (CredentialBinding.accept_iff.mp auth).2 _ (.inl ⟨_,mem⟩)
  obtain ⟨guard,hidden⟩ := security auth
  obtain ⟨pair,inner,outer⟩ := browser auth signatures mem bound who.symm
  refine ⟨who,key,guard,hidden,front,rest,delivery,sig,cut,seen,?_,request,intent,bound,pair,?_,inner,?_⟩
  · apply List.mem_filterMap.mpr
    exact ⟨_,mem,Option.filter_eq_some_iff.mpr ⟨rfl,decide_eq_true who.symm⟩⟩
  · rw [request,← h.audit.codec a.ticket.key]
    exact bound.evidence.signature
  · rw [request]
    exact outer

end SoraSwap.NativeC10User

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProfileProxy
import SoraSwap.PrincipalPrivacy

/-! Check a fixed server registry on every browser signing run. A success
must use the key of the requested environment. The unbound fallback can
serve a read but can never validate a signed transfer. -/
namespace SoraSwap.ProfileHistory

open ProfileGuard
open ProfileProxy (allow joined)
open SignerAccess (Binding)
open ClientEcho (utf8)
open Privacy (Bytes)
open SignedCalls (Context Sent)
open SignerTimeline (Population Event)
open PrincipalAudit (Inputs)
open MultiSigner (events Step)
open CurlRelease.Projection (codecs)

variable {ctx : Context} {r : Registry} {a : SignerJournal.Inputs ctx} {s : Sent ctx}
    {p : Population} {ins : Inputs p} {es fs : List (Event p)} {k : Nat}

def name (s : Sent ctx) := s.exchange.draft.scope.requestedEnv

def publicInputs (a : SignerJournal.Inputs ctx) (s : Sent ctx) :=
  let d := a.destination s
  [Field.json (a.initial s), .json (ctx.json s.call.original), .json s.wire.body,
   .plain d.url,.plain d.unquoted,.plain d.formDecoded,.plain d.accept]

def check (r : Registry) (a : SignerJournal.Inputs ctx) (s : Sent ctx) :=
  let active := resolve r (name s)
  decide (active.secret = some s.call.secret) &&
    decide ((a.destination s).basic = active.basic.map (fun login => utf8 (joined login))) &&
    allow a.codecs (active :: members r) active.basic (publicInputs a s)

theorem checked : check r a s = true ↔
    (resolve r (name s)).secret = some s.call.secret ∧
    (a.destination s).basic = (resolve r (name s)).basic.map (fun login => utf8 (joined login)) ∧
    allow a.codecs (resolve r (name s) :: members r) (resolve r (name s)).basic (publicInputs a s) = true := by
  simp [check,and_assoc]

theorem cannot_sign (missing : r.lookup (name s) = none) : check r a s = false := by
  simp [check,resolve,missing]

theorem selected (ok : check r a s = true) :
    ∃ active, r.lookup (name s) = some active ∧ active.secret = some s.call.secret ∧
      (a.destination s).basic = active.basic.map (fun login => utf8 (joined login)) := by
  cases h : r.lookup (name s) with
  | none => simp [cannot_sign (a := a) h] at ok
  | some b =>
    obtain ⟨secret,auth,_⟩ := checked.mp ok
    exact ⟨b,rfl,by simpa [resolve,h] using secret,by simpa [resolve,h] using auth⟩

theorem visible {x : Bytes} :
    x ∈ PrincipalPrivacy.visible a s ↔ ∃ f ∈ publicInputs a s, (f = .plain x ∨ f = .json x) := by
  simp [PrincipalPrivacy.visible,publicInputs]
  grind

theorem inputs_exact {x : Bytes} :
    x ∈ FragmentJournal.fields a s ↔ x ∈ PrincipalPrivacy.visible a s ∨
      (a.destination s).basic = some x := by
  simp [FragmentJournal.fields,SignerWire.fields,PrincipalPrivacy.visible,or_assoc]

theorem screened (ok : check r a s = true) : CheckedDebits.screened a s = true := by
  obtain ⟨secret,auth,good⟩ := checked.mp ok
  obtain ⟨fields,login⟩ := ProfileProxy.allowed.mp good
  have enrolled := (SignerWire.enrolled (c := a.codecs) (SignerWire.direct s.secret)).1
  have has : s.call.secret ∈ keys (resolve r (name s) :: members r) :=
    key_iff.mpr ⟨enrolled,_,List.mem_cons_self,secret⟩
  apply List.all_eq_true.mpr
  intro x m
  rcases inputs_exact.mp m with present|credential
  · obtain ⟨f,msg,eq⟩ := visible.mp present
    have keyScan := (ProfileGuard.checked.mp (fields _ msg)).1 _ has
    apply List.all_eq_true.mp keyScan
    rcases eq with rfl | rfl <;> simp [layers]
  · rw [auth,Option.map_eq_some_iff] at credential
    obtain ⟨pair,someLogin,rfl⟩ := credential
    exact List.all_eq_true.mp (List.all_eq_true.mp (login pair someLogin) _ has) _ (by simp [layers])

def Protected (r : Registry) (a : SignerJournal.Inputs ctx) (s : Sent ctx) :=
  (∃ active, r.lookup (name s) = some active ∧ active.secret = some s.call.secret ∧
      (a.destination s).basic = active.basic.map (fun login => utf8 (joined login))) ∧
  (∀ other b, (other,b) ∈ r → ∀ f ∈ publicInputs a s, Safe a.codecs b f) ∧
  (∀ other b, (other,b) ∈ r → ∀ key token, b.secret = some token → SignerWire.Bound token key →
    ∀ raw, (a.destination s).basic = some raw → Hidden key (.plain raw))

theorem protected_run (ok : check r a s = true) : Protected r a s := by
  obtain ⟨_,auth,good⟩ := checked.mp ok
  obtain ⟨fields,login⟩ := ProfileProxy.allowed.mp good
  refine ⟨selected ok,fun _ _ reg _ m => all_environments (fields _ m) reg,?_⟩
  intro other b mem key token secret bound raw eq
  rw [auth,Option.map_eq_some_iff] at eq
  obtain ⟨pair,someLogin,rfl⟩ := eq
  exact key_hidden (login _ someLogin)
    (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩))) secret bound

def inspect (r : Registry) (ins : Inputs p) : Event p → Bool
  | .send k evt => match evt.project with
    | .call run => check r (ins k) run
    | .other _ => true
  | _ => true

def audit (r : Registry) (ins : Inputs p) (es : List (Event p)) :=
  es.all (inspect r ins)

theorem append : audit r ins (es ++ fs) = (audit r ins es && audit r ins fs) := by
  exact List.all_append

theorem on_event {e : Event p} (ok : inspect r ins e = true) : PrincipalAudit.clean ins e = true := by
  cases e with
  | send i event =>
    cases h : event.project with
    | other => simp [PrincipalAudit.clean,h]
    | call run =>
      simp only [inspect,PrincipalAudit.clean,h] at ok ⊢
      exact screened ok
  | _ => rfl

theorem clean (ok : audit r ins es = true) : es.all (PrincipalAudit.clean ins) = true :=
  List.all_eq_true.mpr fun _ m => on_event (List.all_eq_true.mp ok _ m)

theorem browser {d : BrowserSubmission.Delivery (p.context k)}
    (ok : audit r ins es = true) (m : Event.send k (.browser d) ∈ es) :
    Protected r (ins k) d.sent :=
  protected_run (List.all_eq_true.mp ok _ m)

theorem sent_bytes {d : BrowserSubmission.Delivery (p.context k)}
    (ok : audit r ins es = true) (m : Event.send k (.browser d) ∈ es)
    {other : String} {b : Binding} (mem : (other,b) ∈ r) :
    Safe (ins k).codecs b (.json d.sent.req.body) :=
  (browser ok m).2.1 _ _ mem _ (by
    change Field.json d.sent.wire.body ∈ _
    simp [publicInputs])

variable {n : Nat} {xs l t : List (Step p n)} {x : MultiSigner.Call n}
    {opening final : Ledger.State n} {users : MultiSigner.Directory} {permit : EffectAudit.Permits n}
    {book left : List (PrincipalLimits.Ticket n)}

-- This audit permits distinct Basic pairs for different environments.
def review (r : Registry) (ins : Inputs p) (users : MultiSigner.Directory) (opening : Ledger.State n)
    (xs : List (Step p n)) (permit : EffectAudit.Permits n) (book : List (PrincipalLimits.Ticket n)) :=
  SharedSafety.accept users opening xs permit && audit r ins (events xs) &&
    (PrincipalLimits.run p.verification book (PostedHistory.posted opening xs)).isSome

theorem reviewed : review r ins users opening xs permit book = true ↔
    PrincipalAudit.accept users opening xs permit ins book = true ∧ audit r ins (events xs) = true := by
  simp only [review,PrincipalAudit.accept,Bool.and_eq_true]
  exact ⟨fun ⟨⟨guard,all⟩,paid⟩ => ⟨⟨⟨guard,clean all⟩,paid⟩,all⟩,
    fun ⟨⟨⟨guard,_⟩,paid⟩,all⟩ => ⟨⟨guard,all⟩,paid⟩⟩

theorem atCall (ok : review r ins users opening xs permit book = true)
    (run : PrincipalLimits.run p.verification book (PostedHistory.posted opening xs) = some left)
    (loc : xs = l ++ .invoke x :: t)
    (ran : Ledger.run x.inv.auth (MultiSigner.ledger opening l) x.inv.ops = some final)
    (active : x.inv.ops ≠ []) :
    ∃ i q d sig, PrincipalAudit.Receipt xs l t x opening final i q permit ins book left ∧
      Event.send i (.browser d) ∈ events l ∧ q.val = d.sent.req ∧ BrowserSubmission.Bound d sig ∧
      Protected r (ins i) d.sent ∧
      ∀ other b, (other,b) ∈ r → Safe (ins i).codecs b (.json q.val.body) := by
  obtain ⟨accepted,all⟩ := reviewed.mp ok
  obtain ⟨i,q,result⟩ := PrincipalAudit.atCall accepted run loc ran active
  obtain ⟨sig,d,before,after,order,_,eq,bound,_⟩ := result.source
  have prior : Event.send i (.browser d) ∈ events l := by rw [order]; simp
  have seen : Event.send i (.browser d) ∈ events xs := by
    rw [loc,events,List.filterMap_append]
    exact List.mem_append_left _ prior
  refine ⟨i,q,d,sig,result,prior,eq,bound,browser all seen,?_⟩
  rw [eq]
  exact fun _ _ mem => sent_bytes all seen mem

end SoraSwap.ProfileHistory

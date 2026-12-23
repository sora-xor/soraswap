/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalTotals
import SoraSwap.CheckedDebits

/-! Check exact ordered effects, prior browser delivery, fragment
protection and withdrawals from the same finite approval book. -/
namespace SoraSwap.PrincipalAudit
open PrincipalLimits
open PostedHistory (posted batch)
open MultiSigner (Call Step Directory events ledger invocations)
open SignerTimeline (Population Event)
open Ledger (State)
open CanonicalRequest (Accepted)
open EffectAudit (Permits)
open BrowserSubmission (Delivery)
open Privacy (Bytes)

abbrev Inputs (p : Population) := ∀ k, SignerJournal.Inputs (p.context k)

variable {p : Population} {n : Nat}

def clean (inputs : Inputs p) : Event p → Bool
  | .send k event => match event.project with
    | .call sent => CheckedDebits.screened (inputs k) sent
    | .other _ => true
  | _ => true

def accept (users : Directory) (s : State n) (xs : List (Step p n))
    (allow : Permits n) (inputs : Inputs p) (book : List (Ticket n)) :=
  SharedSafety.accept users s xs allow &&
    (events xs).all (clean inputs) &&
    (run p.verification book (posted s xs)).isSome

variable {users : Directory} {s t : State n} {xs l r : List (Step p n)} {allow : Permits n}
    {inputs : Inputs p} {book unused : List (Ticket n)} {k : Nat} {req : Accepted} {x : Call n}

theorem accepted :
    accept users s xs allow inputs book = true ↔
      SharedCheck.accepted s xs = true ∧ EffectAudit.accept users s xs allow = true ∧
      (∀ e ∈ events xs, clean inputs e = true) ∧
      ∃ unused, run p.verification book (posted s xs) = some unused := by
  simp [accept,SharedSafety.accept,Option.isSome_iff_exists,and_assoc]

theorem before (ok : accept users s (l ++ r) allow inputs book = true) :
    accept users s l allow inputs book = true := by
  obtain ⟨keys,permit,check,remaining,pass⟩ := accepted.mp ok
  obtain ⟨mid,pre,_⟩ := PrincipalTotals.cut pass
  refine accepted.mpr ⟨(SharedCheck.split keys).1,EffectAudit.accept_prefix permit,?_,mid,pre⟩
  intro e m
  exact check _ (by rw [events,List.filterMap_append]; exact List.mem_append_left _ m)

def Private (inputs : Inputs p) (k : Nat) (req : Accepted) (d : Delivery (p.context k)) :=
  SignerJournal.Private (inputs k) d.sent req ∧
    ∀ field ∈ FragmentJournal.fields (inputs k) d.sent, ∀ part, List.IsInfix part field →
      SignerWire.Safe (inputs k).codecs d.sent.call.secret (p.secret k) part

theorem delivery (ok : accept users s xs allow inputs book = true)
    {d : Delivery (p.context k)} (m : Event.send k (.browser d) ∈ events xs)
    (same : req.val = d.sent.req) : Private inputs k req d := by
  exact CheckedDebits.protectedSend (run := d.sent) (a := inputs k) ((accepted.mp ok).2.2.1 _ m) same

def Issued (s t : State n) (l r : List (Step p n)) (x : Call n)
    (k : Nat) (q : Accepted) (book unused : List (Ticket n)) :=
  ∃ pre post ticket, run p.verification book (posted s l) = some pre ∧
    consume p.verification pre (batch x) = some post ∧
    run p.verification post (posted t r) = some unused ∧
    ticket ∈ pre ∧ ticket ∈ book ∧ ticket ∉ post ∧ ticket ∉ unused ∧
    identity ticket = (p.verification k,q.val) ∧
    ∀ u, cost u x.inv.ops ≤ limit ticket u

theorem issued (pass : run p.verification book (posted s xs) = some unused)
    (loc : xs = l ++ .invoke x :: r) (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) (tag : x.tag = some (k,req)) :
    Issued s t l r x k req book unused := by
  have first := TicketLedger.ok.mp pass
  obtain ⟨pre,post,a,step,z⟩ := PostedHistory.atCall first.2 loc ran active
  have cut : run p.verification book (posted s l) = some pre := TicketLedger.ok.mpr ⟨first.1,a⟩
  obtain ⟨good,sub⟩ := TicketLedger.remains cut
  obtain ⟨ticket,mem,id,within,rfl⟩ := (consume_iff good).mp step
  have finish : run p.verification (remove pre (identity ticket)) (posted t r) = some unused :=
    TicketLedger.ok.mpr ⟨restrict good List.filter_sublist,z⟩
  have gone : ticket ∉ remove pre (identity ticket) := by simp [remove]
  refine ⟨pre,_,ticket,cut,step,finish,mem,sub.subset mem,gone,
    fun h => gone ((TicketLedger.remains finish).2.subset h),?_,within⟩
  simpa [SharedCheck.request,batch,tag] using id.symm

def Source (l : List (Step p n)) (k : Nat) (req : Accepted) (inputs : Inputs p) :=
  ∃ sig d left right,
    events l = left ++ .send k (.browser d) :: right ∧
    p.fields k req.val.body "signature_b64" = some sig ∧
    req.val = d.sent.req ∧ BrowserSubmission.Bound d sig ∧ Private inputs k req d ∧
    ∀ i, SignerTimeline.Before (events l) i
      (.signature k (CanonicalRequest.signed (p.sha k) req.val)) ↔ left.length < i

structure Receipt (xs l r : List (Step p n)) (x : Call n) (s t : State n)
    (k : Nat) (req : Accepted) (allow : Permits n) (inputs : Inputs p)
    (book unused : List (Ticket n)) : Prop where
  tagged : x.tag = some (k,req)
  ordered : allow k req.val = some x.inv.ops
  issued : Issued s t l r x k req book unused
  source : Source l k req inputs
  protectedKey : ∀ j, ¬ SignerTimeline.Before (events xs) j (.key k)
  aliases : SharedSafety.Coherent (events xs) →
    SharedSafety.Secure xs l r t k req ∧
    ∃ j d, SharedSafety.Earliest l k req j d ∧ Private inputs j req d

theorem atCall (ok : accept users s xs allow inputs book = true)
    (pass : run p.verification book (posted s xs) = some unused)
    (loc : xs = l ++ .invoke x :: r) (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    ∃ k req, Receipt xs l r x s t k req allow inputs book unused := by
  obtain ⟨shared,policy,_⟩ := accepted.mp ok
  obtain ⟨k,q,tag,ops,origin,key⟩ := EffectAudit.atCall policy loc ran active
  have prior := before (l := l) (r := .invoke x :: r) (loc ▸ ok :
    accept users s (l ++ .invoke x :: r) allow inputs book = true)
  refine ⟨k,q,tag,ops,issued pass loc ran active tag,?_,key,?_⟩
  · obtain ⟨sig,d,left,right,pos,s,eq,bound,cut⟩ := origin
    exact ⟨sig,d,left,right,pos,s,eq,bound,delivery prior (by rw [pos]; simp) eq,cut⟩
  intro dir
  have safe := SharedSafety.secure dir shared loc ran active tag origin
  obtain ⟨j,d,early⟩ := safe.first
  obtain ⟨left,right,pos,_⟩ := early.2
  exact ⟨safe,j,d,early,delivery prior (by rw [pos]; simp) early.1.2.2.1⟩

structure Verified (entries : List AssetAccess.Entry) (users : Directory) (s : State n)
    (xs : List (Step p n)) (allow : Permits n) (inputs : Inputs p)
    (book unused : List (Ticket n)) : Prop where
  effects : EffectAudit.Verified entries users s xs allow
  spent : run p.verification book (posted s xs) = some unused
  totals : PrincipalTotals.Totals book unused s xs
  receipts : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k req, Receipt xs l r x s t k req allow inputs book unused
  sends : ∀ k (d : Delivery (p.context k)) (q : Accepted),
    .send k (.browser d) ∈ events xs → q.val = d.sent.req → Private inputs k q d

variable {entries : List AssetAccess.Entry}

theorem sound (approved : AssetAccess.approved entries = true)
    (mapped : AssetTrace.Mapped entries (invocations xs))
    (ok : accept users s xs allow inputs book = true)
    (pass : run p.verification book (posted s xs) = some unused) :
    Verified entries users s xs allow inputs book unused := by
  exact ⟨EffectAudit.sound approved mapped (accepted.mp ok).2.1,pass,
    PrincipalTotals.exactTotals pass,fun _ _ _ _ => atCall ok pass,fun _ _ _ => delivery ok⟩

def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : State n) (xs : List (Step p n))
    (allow : Permits n) (inputs : Inputs p) (book : List (Ticket n)),
    AssetTrace.Mapped entries (invocations xs) → accept users s xs allow inputs book = true →
    ∀ l r, xs = l ++ r → ∃ unused, Verified entries users s l allow inputs book unused

theorem verified (pass : AssetAccess.approved entries = true) : Checked entries := by
  intro n p users s xs allow inputs book mapped ok l r loc
  subst xs
  have pre := before ok
  obtain ⟨unused,h⟩ := (accepted.mp pre).2.2.2
  refine ⟨unused,sound pass ?_ pre h⟩
  intro x mem
  apply mapped x
  simp only [invocations,List.filterMap_append]
  exact List.mem_append_left _ mem

end SoraSwap.PrincipalAudit

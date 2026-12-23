/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsEmpty
import SoraSwap.OptionsPrivacy
import SoraSwap.NoticeSecurity

/-!
Check one interval with fixed product configuration and oracle inputs.
Each invocation carries the host outcome. All commits pass the same
signer, approval and custody checks, even when no balance changes.
-/
namespace SoraSwap.OptionsNotices
open MultiSigner (Call ledger invocations events)
open NoticeTrace (Entry notices steps consistent)
open OptionsPosted (Manager State Action Route History)
open OptionsLifetime (Ready Request)
open OptionsPrivacy (policy exercise)
open PrincipalCheckpoint (Checkpoint Payment)
open PostedHistory (batch scan lookup lookup_iff Policy Approved)
open AssetPermit (Approval)
open SignerTimeline (Population)
open RequestSigning.Projection (Network)
open WireList (Capture)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {mgr : Manager n m p} {sc : Ledger.Asset → Nat}
  {s u w z : State n m p} {chain : UInt16} {net : Network} {d : Policy n}
  {inputs : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Entry pop n)} {vs : List Capture}
  {x : Call n} {out prior : Ledger.State n} {a : Approval n}
  {route : Route} {actor : Fin n} {act : Action n m p}

instance (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (i : Action n m p) :
    Decidable (Request sc mgr i) := by
  cases i <;> unfold Request <;> infer_instance

def aligned (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (d : Policy n)
    (b : PostedHistory.Batch n) : Bool :=
  ((lookup d b).bind fun a => (OptionsPosted.route b.name).bind fun route =>
    OptionsPosted.read mgr d.resolve a.ticket route).any fun act => decide (Request sc mgr act)

def step (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (d : Policy n)
    (u : State n m p) (b : PostedHistory.Batch n) :=
  if aligned sc mgr d b then
    if b.ops.isEmpty then OptionsEmpty.step d mgr u b else OptionsPosted.step d mgr u b
  else none

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start : Checkpoint n) (xs : List (Entry pop n)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (book : List (Approval n))
    (s : State n m p) := do
  let last ← NoticeAudit.review chain net env inputs guard start xs vs
  let z ← scan (step sc mgr (policy env book)) s (notices xs)
  return (last,z)

theorem passes :
    review chain net env inputs guard start xs vs sc mgr book s = some (last,z) ↔
    NoticeAudit.Passed chain net env inputs guard start last xs vs ∧
    scan (step sc mgr (policy env book)) s (notices xs) = some z := by
  rw [← NoticeAudit.accepted]
  simp [review,Option.bind_eq_some_iff]

def Applied (d : Policy n) (mgr : Manager n m p) (u : State n m p) (x : Call n)
    (w : State n m p) (a : Approval n) (route : Route) (actor : Fin n) (act : Action n m p) :=
  OptionsPosted.Applied d mgr u x w a route actor act ∨
  OptionsEmpty.Applied d mgr u x w a route actor act

theorem Applied.approved (app : Applied d mgr u x w a route actor act) :
    Approved d (batch x) a := by
  exact app.elim (fun h => h.approved) (fun h => h.approved)

theorem Applied.decoded (app : Applied d mgr u x w a route actor act)
    (ok : aligned sc mgr d (batch x) = true) : Request sc mgr act := by
  have name : (batch x).name = route.name := app.elim (fun h => h.entry) (fun h => h.entry)
  have decoded : OptionsPosted.read mgr d.resolve a.ticket route = some act :=
    app.elim (fun h => h.decoded) (fun h => h.decoded)
  rw [aligned,lookup_iff.mpr app.approved,Option.bind_some,name,OptionsPosted.named,
    Option.bind_some,decoded] at ok
  exact of_decide_eq_true ok

structure At (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (s u : State n m p)
    (l : Ledger.State n) : Prop where
  safe : Ready sc mgr.config u.cash u.next
  opening : mgr.opening ≤ u.slot
  history : History mgr s u
  balances : u.ledger = l

theorem At.ready (h : At sc mgr s u prior) : OptionsPosted.Ready mgr u := by
  exact ⟨h.safe.scale.sound,h.opening⟩

theorem At.restart (h : At sc mgr s u prior) : At sc mgr u u prior := by
  exact ⟨h.safe,h.opening,.refl _ _,h.balances⟩

theorem advance (scale : sc mgr.config.asset = mgr.scale.val) (h : At sc mgr s u prior)
    (ran : Ledger.run x.inv.auth prior x.inv.ops = some out)
    (ok : step sc mgr d u (batch x) = some w) :
    At sc mgr s w out ∧ Ledger.run (LedgerScale.checked sc x.inv.auth) u.ledger x.inv.ops = some out ∧
    ∃ a route actor act, Applied d mgr u x w a route actor act ∧ OptionsScale.Request sc mgr u act := by
  rw [← h.balances] at ran
  unfold step at ok
  split at ok
  · rename_i grid
    split at ok
    · obtain ⟨a,r,who,i,app⟩ := OptionsEmpty.applied ok
      obtain ⟨_,sel,done,_⟩ := app.selected
      obtain ⟨empty,same,_⟩ := app.unchanged
      have both : Applied d mgr u x w a r who i := .inr app
      have args := both.decoded grid
      have next := OptionsLifetime.write h.safe sel scale args done (mgr.now a.ticket)
      rw [empty,Ledger.run,Option.some.injEq] at ran
      refine ⟨⟨?_,?_,h.history.record h.ready app.clock sel done app.result,same.trans ran⟩,
        by rw [empty,Ledger.run,ran],a,r,who,i,both,OptionsLifetime.request h.safe sel args done⟩
      · rw [congrArg OptionsPosted.State.next app.result]
        exact next
      · rw [app.result]; exact Nat.le_trans h.opening app.clock
    · obtain ⟨paid,a,r,who,i,app⟩ := OptionsPosted.applied ran ok
      obtain ⟨_,sel,done,_⟩ := app.selected
      have both : Applied d mgr u x w a r who i := .inl app
      have args := both.decoded grid
      have req := OptionsLifetime.request h.safe sel args done
      have checked := (OptionsScale.applied app h.safe.scale scale req).2.1
      refine ⟨⟨?_,(app.preserved h.ready).2,h.history.extend app h.ready,paid⟩,
        paid ▸ checked,a,r,who,i,both,req⟩
      rw [congrArg OptionsPosted.State.next app.result]
      exact OptionsLifetime.write h.safe sel scale args done (mgr.now a.ticket)
  · contradiction

theorem kept (scale : sc mgr.config.asset = mgr.scale.val) (h : At sc mgr s u prior)
    (status : consistent prior xs = true) (ok : scan (step sc mgr d) u (notices xs) = some z) :
    At sc mgr s z (ledger prior (steps xs)) := by
  exact NoticeTrace.preserves (At sc mgr s) (fun _ _ _ _ _ a b c => (advance scale a b c).1)
    h status ok

/-- The approved ticket, parsed request, browser release and exact capture
    all refer to the same signer, bytes, route and call. -/
def Signed (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs l r : List (Entry pop n)) (vs : List Capture)
    (x : Call n) (out : Ledger.State n) (a : Approval n) :=
  ∃ k q rule v limit d sig,
    x.tag = some (k,q) ∧ a.ticket.key = k ∧ a.ticket.request = q.val ∧
    SourceValidity.Result env k q.val x.inv.ops a.ticket rule ∧
    Payment chain net pop start last vs (notices l).length (batch x) k v limit ∧
    limit.request = a.ticket.request ∧ v.body = a.ticket.request.body ∧
    PrincipalFrame.Released (steps l) inputs k q v d sig ∧
    CredentialBinding.Confirmed guard.derive d.sent sig ∧
    PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) a.ticket.request.body ∧
    SharedSafety.Secure (steps xs) (steps l) (steps r) out k q

theorem signed (proof : NoticeSecurity.Linked chain net env inputs guard start last xs l r vs x out)
    (app : Applied (policy env book) mgr u x w a route actor act) :
    Signed chain net env inputs guard start last xs l r vs x out a := by
  obtain ⟨k,q,ticket,rule,v,limit,d,sig,tag,src,_,payment,eq,delivery,keys,privateBody,secure⟩ := proof
  obtain ⟨j,req,mark,_,issued⟩ := app.approved
  simp only [batch,tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at mark
  obtain ⟨rfl,rfl⟩ := mark
  obtain ⟨_,key,request⟩ := issued.record
  have matchTicket := src.unique a.ticket issued.valid key request
  subst ticket
  have bytes : v.body = a.ticket.request.body := by rw [← payment.body,eq,request]
  exact ⟨_,q,rule,v,limit,d,sig,tag,key,request,src,payment,eq.trans request.symm,
    bytes,delivery,keys,bytes ▸ privateBody,secure⟩

theorem unique (proof : Signed chain net env inputs guard start last xs l r vs x out a)
    (app : Applied (policy env book) mgr u x w a route actor act)
    {other : Approval n} (mem : other ∈ book) (key : other.ticket.key = a.ticket.key)
    (request : other.ticket.request = a.ticket.request) :
    other = a ∧ ∀ t, AssetIntent.Valid env.network env.users AssetSignatures.all t →
      t.key = a.ticket.key → t.request = a.ticket.request → t = a.ticket := by
  obtain ⟨_,_,_,_,_,_,_,_,i,q,src,_⟩ := proof
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  obtain ⟨_,k,req⟩ := issued.record
  exact ⟨issued.unique mem (key.trans k) (request.trans req),
    fun t valid signer msg => src.unique t valid (signer.trans i) (msg.trans q)⟩

theorem hidden (loc : xs = l ++ .invoke x true :: r)
    (proof : Signed chain net env inputs guard start last xs l r vs x out a) :
    SharedSafety.Protected (steps xs) a.ticket.key ∧
    (∀ part, List.IsInfix part a.ticket.request.body → ∀ view, CurlRelease.Reading part view →
      PrincipalPrivacy.Hidden (pop.secret a.ticket.key) view) ∧
    PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) a.ticket.request.body := by
  obtain ⟨k,_,_,_,_,d,_,_,key,_,_,_,_,_,released,_,screened,secure⟩ := proof
  have used : CredentialBinding.Uses (events (steps xs)) k := by
    refine .inl ⟨.browser d,?_⟩
    rw [show steps xs = steps l ++ .invoke x :: steps r by simp [loc,steps],events,List.filterMap_append]
    exact List.mem_append_left _ released.prior
  rw [key]
  exact ⟨secure.privateKey,fun part mem view read => (screened part mem view read).1 k (.inl used),screened⟩

theorem no_reuse (h : NoticeAudit.Passed chain net env inputs guard start last xs vs)
    (loc : xs = l ++ .invoke x true :: r)
    (proof : Signed chain net env inputs guard start last xs l r vs x out a)
    {b : PostedHistory.Batch n} (later : b ∈ notices r) {j : Nat} {q : CanonicalRequest.Request}
    (tag : b.tag = some (j,q)) (alias : pop.verification j = pop.verification a.ticket.key) :
    q ≠ a.ticket.request ∧ CanonicalRequest.signed (pop.sha j) q ≠
      CanonicalRequest.signed (pop.sha a.ticket.key) a.ticket.request := by
  obtain ⟨_,_,_,_,_,_,_,mark,key,req,_⟩ := proof
  rw [key,req]
  rw [key] at alias
  exact NoticeAudit.no_reuse h loc mark later tag alias

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Entry pop n)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (book : List (Approval n))
    (s z : State n m p) : Prop where
  scale : sc mgr.config.asset = mgr.scale.val
  audit : NoticeAudit.Passed chain net env inputs guard start last xs vs
  closing : At sc mgr s z last.native.balances
  prefixes : ∀ l r, xs = l ++ r →
    ∃ u, scan (step sc mgr (policy env book)) s (notices l) = some u ∧
      At sc mgr s u (ledger start.native.balances (steps l))
  calls : ∀ l x r, xs = l ++ .invoke x true :: r →
    ∃ u w a route actor act,
      scan (step sc mgr (policy env book)) s (notices l) = some u ∧
      step sc mgr (policy env book) u (batch x) = some w ∧
      Applied (policy env book) mgr u x w a route actor act ∧
      Signed chain net env inputs guard start last xs l r vs x w.ledger a ∧
      At sc mgr s u (ledger start.native.balances (steps l)) ∧ At sc mgr s w w.ledger ∧
      Ledger.run (LedgerScale.checked sc x.inv.auth) u.ledger x.inv.ops = some w.ledger ∧
      OptionsScale.Request sc mgr u act ∧ History mgr w z

theorem verified (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, pop.fields k = BodyCodec.decode)
    (safe : Ready sc mgr.config s.cash s.next) (opened : mgr.opening ≤ s.slot)
    (balances : s.ledger = start.native.balances) (scale : sc mgr.config.asset = mgr.scale.val)
    (ok : review chain net env inputs guard start xs vs sc mgr book s = some (last,z)) :
    Result chain net env inputs guard start last xs vs sc mgr book s z := by
  obtain ⟨pass,ran⟩ := passes.mp ok
  have initial : At sc mgr s s start.native.balances := ⟨safe,opened,.refl _ _,balances⟩
  refine ⟨scale,pass,pass.balances.symm ▸ kept scale initial pass.status ran,?_,?_⟩
  · intro l r loc
    obtain ⟨u,first,_⟩ := NoticeTrace.cut ran loc
    have both := pass.status
    rw [loc,NoticeTrace.append,Bool.and_eq_true] at both
    exact ⟨u,first,kept scale initial both.1 first⟩
  intro l x r loc
  obtain ⟨pre,out,paid,tail⟩ := NoticeTrace.occurrence pass.status loc
  obtain ⟨t,done,proof⟩ := NoticeSecurity.linked pass valid codec loc
  cases Option.some.inj (done.symm.trans paid)
  obtain ⟨u,w,first,one,rest⟩ := NoticeTrace.atCall ran loc
  have before := kept scale initial pre first
  obtain ⟨after,checked,a,route,actor,act,app,args⟩ := advance scale before done one
  have later := kept scale after.restart tail rest
  have eq := after.balances
  subst out
  exact ⟨u,w,a,route,actor,act,first,one,app,signed proof app,before,after,checked,args,later.history⟩

end SoraSwap.OptionsNotices

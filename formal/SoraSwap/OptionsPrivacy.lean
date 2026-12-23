/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsScale
import SoraSwap.PrincipalSettlement

/-!
Offline check of an options interval with one opening ledger, one user
directory and the same ordered calls for the product and signer checks.
The scan is for posted transfers. Mark changes and empty notices require
interval boundaries in the options model. Security here is relative to
the supplied observer, signing assumptions and complete event history.
-/
namespace SoraSwap.OptionsPrivacy
open MultiSigner (Step Call ledger invocations events)
open OptionsPosted (Manager State Applied Action Route)
open PrincipalCheckpoint (Checkpoint Payment)
open PostedHistory (posted batch scan lookup lookup_iff)
open AssetPermit (Approval)
open SignerTimeline (Population)
open RequestSigning.Projection (Network)
open WireList (Capture)
open OptionsScale (Request Ready)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {mgr : Manager n m p} {sc : Ledger.Asset → Nat}
  {s u w z : State n m p} {chain : UInt16} {net : Network}
  {inputs : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Step pop n)} {vs : List Capture}
  {x : Call n} {out : Ledger.State n} {a : Approval n}
  {route : Route} {actor : Fin n} {act : Action n m p}

def policy (env : SourceBatch.Inputs n) (book : List (Approval n)) : PostedHistory.Policy n :=
  ⟨env.network,env.users,env.resolve,book⟩

instance (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (s : State n m p) (i : Action n m p) :
    Decidable (Request sc mgr s i) := by
  cases i <;> unfold Request <;> infer_instance

def budget (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (d : PostedHistory.Policy n)
    (u : State n m p) (b : PostedHistory.Batch n) : Bool :=
  ((lookup d b).bind fun a => (OptionsPosted.route b.name).bind fun route =>
    OptionsPosted.read mgr d.resolve a.ticket route).any fun act => decide (Request sc mgr u act)

def step (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (d : PostedHistory.Policy n)
    (u : State n m p) (b : PostedHistory.Batch n) :=
  if budget sc mgr d u b then OptionsPosted.step d mgr u b else none

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start : Checkpoint n) (xs : List (Step pop n)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (book : List (Approval n))
    (s : State n m p) := do
  let last ← PrincipalSettlement.advance chain net env inputs guard start xs vs
  let z ← scan (step sc mgr (policy env book)) s (posted start.native.balances xs)
  return (last,z)

theorem passes :
    review chain net env inputs guard start xs vs sc mgr book s = some (last,z) ↔
    PrincipalSettlement.advance chain net env inputs guard start xs vs = some last ∧
    scan (step sc mgr (policy env book)) s (posted start.native.balances xs) = some z := by
  simp [review,Option.bind_eq_some_iff]

theorem decoded {d : PostedHistory.Policy n} (app : Applied d mgr u x w a route actor act)
    (ok : budget sc mgr d u (batch x) = true) : Request sc mgr u act := by
  have name : (batch x).name = route.name := app.entry
  rw [budget,lookup_iff.mpr app.approved,Option.bind_some,name,OptionsPosted.named,
    Option.bind_some,app.decoded] at ok
  exact of_decide_eq_true ok

theorem advance {d : PostedHistory.Policy n}
    (scale : sc mgr.config.asset = mgr.scale.val)
    (safe : Ready sc mgr.config u.cash) {prior : Ledger.State n} (same : u.ledger = prior)
    (ran : Ledger.run x.inv.auth prior x.inv.ops = some out)
    (ok : step sc mgr d u (batch x) = some w) :
    w.ledger = out ∧ Ready sc mgr.config w.cash ∧
    Ledger.run (LedgerScale.checked sc x.inv.auth) u.ledger x.inv.ops = some out ∧
    ∃ a route actor act, Applied d mgr u x w a route actor act ∧ Request sc mgr u act := by
  unfold step at ok
  split at ok
  · rename_i room
    rw [← same] at ran
    obtain ⟨paid,a,r,i,act,app⟩ := OptionsPosted.applied ran ok
    have inputs := decoded app room
    obtain ⟨next,checked,_⟩ := OptionsScale.applied app safe scale inputs
    exact ⟨paid,next,paid ▸ checked,a,r,i,act,app,inputs⟩
  · contradiction

theorem kept {d : PostedHistory.Policy n} {initial : Ledger.State n}
    (scale : sc mgr.config.asset = mgr.scale.val)
    (safe : Ready sc mgr.config s.cash) (same : s.ledger = initial)
    (ok : scan (step sc mgr d) s (posted initial xs) = some z) :
    Ready sc mgr.config z.cash ∧ z.ledger = ledger initial xs := by
  refine PostedHistory.preserves (fun v l => Ready sc mgr.config v.cash ∧ v.ledger = l)
    ?_ ⟨safe,same⟩ ok
  intro before after call l t prior _ ran one
  obtain ⟨paid,next,_⟩ := advance scale prior.1 prior.2 ran one
  exact ⟨next,paid⟩

/-- The signed request identifies the exact approval used by the book,
    including its decoded arguments. The capture uses the ordinal of
    this successful call, even if another call has the same method. -/
def Signed (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs l r : List (Step pop n)) (vs : List Capture)
    (x : Call n) (out : Ledger.State n) (a : Approval n) :=
  ∃ k q rule v limit d sig,
    x.tag = some (k,q) ∧ a.ticket.key = k ∧ a.ticket.request = q.val ∧
    SourceValidity.Result env k q.val x.inv.ops a.ticket rule ∧
    Payment chain net pop start last vs (posted start.native.balances l).length (batch x) k v limit ∧
    limit.request = a.ticket.request ∧ v.body = a.ticket.request.body ∧
    PrincipalFrame.Released l inputs k q v d sig ∧
    CredentialBinding.Confirmed guard.derive d.sent sig ∧
    PrincipalPrivacy.Protected guard.toSelection (events xs) a.ticket.request.body ∧
    SharedSafety.Secure xs l r out k q

theorem signed (proof : PrincipalSettlement.Linked chain net env inputs guard start last xs l r vs x out)
    (app : Applied (policy env book) mgr u x w a route actor act) :
    Signed chain net env inputs guard start last xs l r vs x out a := by
  obtain ⟨k,q,ticket,rule,v,limit,d,sig,receipt,src,_,payment,eq,delivery,keys,privateBody,secure⟩ := proof
  obtain ⟨j,req,tag,_,issued⟩ := app.approved
  rw [batch] at tag
  simp only [receipt.tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
  obtain ⟨rfl,rfl⟩ := tag
  obtain ⟨_,key,request⟩ := issued.record
  have matchTicket := src.unique a.ticket issued.valid key request
  subst ticket
  have bytes : v.body = a.ticket.request.body := by rw [← payment.body,eq,request]
  exact ⟨_,q,rule,v,limit,d,sig,receipt.tagged,key,request,src,payment,eq.trans request.symm,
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

/-- The signing user is active by the prior browser delivery. Thus the
    seed exclusion on this body does not depend on an idle-user list. -/
theorem hidden (loc : xs = l ++ .invoke x :: r)
    (proof : Signed chain net env inputs guard start last xs l r vs x out a) :
    SharedSafety.Protected xs a.ticket.key ∧
    (∀ part, List.IsInfix part a.ticket.request.body → ∀ view, CurlRelease.Reading part view →
      PrincipalPrivacy.Hidden (pop.secret a.ticket.key) view) ∧
    PrincipalPrivacy.Protected guard.toSelection (events xs) a.ticket.request.body := by
  obtain ⟨k,_,_,_,_,d,_,_,key,_,_,_,_,_,released,_,screened,secure⟩ := proof
  have used : CredentialBinding.Uses (events xs) k := by
    refine .inl ⟨.browser d,?_⟩
    rw [loc,events,List.filterMap_append]
    exact List.mem_append_left _ released.prior
  rw [key]
  exact ⟨secure.privateKey,fun part mem view read => (screened part mem view read).1 k (.inl used),screened⟩

theorem no_reuse (proof : Signed chain net env inputs guard start last xs l r vs x out a)
    {b : PostedHistory.Batch n} (later : b ∈ posted out r) {j : Nat} {q : CanonicalRequest.Request}
    (tag : b.tag = some (j,q)) (alias : pop.verification j = pop.verification a.ticket.key) :
    q ≠ a.ticket.request ∧ CanonicalRequest.signed (pop.sha j) q ≠
      CanonicalRequest.signed (pop.sha a.ticket.key) a.ticket.request := by
  obtain ⟨_,_,_,_,_,_,_,_,key,req,_,_,_,_,_,_,_,secure⟩ := proof
  rw [key,req]
  rw [key] at alias
  exact secure.unused b later j q tag alias

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Step pop n)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (book : List (Approval n))
    (s z : State n m p) : Prop where
  balances : s.ledger = start.native.balances
  scale : sc mgr.config.asset = mgr.scale.val
  audit : PrincipalSettlement.Result chain net env inputs guard start last xs vs
  product : OptionsPosted.Checked (policy env book) mgr s xs z
  prefixes : ∀ l r, xs = l ++ r →
    ∃ u, scan (step sc mgr (policy env book)) s (posted start.native.balances l) = some u ∧
      Ready sc mgr.config u.cash ∧ u.ledger = ledger start.native.balances l
  calls : ∀ l x r out, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.native.balances l) x.inv.ops = some out → x.inv.ops ≠ [] →
    ∃ u w a route actor act,
      scan (step sc mgr (policy env book)) s (posted start.native.balances l) = some u ∧
      step sc mgr (policy env book) u (batch x) = some w ∧
      Applied (policy env book) mgr u x w a route actor act ∧
      Signed chain net env inputs guard start last xs l r vs x out a ∧
      Ready sc mgr.config u.cash ∧ Ready sc mgr.config w.cash ∧
      u.ledger = ledger start.native.balances l ∧ w.ledger = out ∧
      Ledger.run (LedgerScale.checked sc x.inv.auth) u.ledger x.inv.ops = some out ∧
      OptionsPosted.History mgr w z

private theorem forget {d : PostedHistory.Policy n} {bs : List (PostedHistory.Batch n)}
    (ok : scan (step sc mgr d) s bs = some z) :
    scan (OptionsPosted.step d mgr) s bs = some z := by
  induction bs generalizing s with
  | nil => exact ok
  | cons b bs ih =>
    obtain ⟨v,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    unfold step at one
    split at one
    · exact Option.bind_eq_some_iff.mpr ⟨v,one,ih rest⟩
    · contradiction

theorem verified (approved : AssetAccess.approved env.model.entries = true)
    (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, pop.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped env.model.entries (invocations xs))
    (safe : Ready sc mgr.config s.cash) (opened : mgr.opening ≤ s.slot)
    (balances : s.ledger = start.native.balances) (scale : sc mgr.config.asset = mgr.scale.val)
    (ok : review chain net env inputs guard start xs vs sc mgr book s = some (last,z)) :
    Result chain net env inputs guard start last xs vs sc mgr book s z := by
  obtain ⟨pass,ran⟩ := passes.mp ok
  have audit := PrincipalSettlement.sound approved valid codec mapped pass
  have base : OptionsPosted.Ready mgr s := ⟨safe.sound,opened⟩
  have product : OptionsPosted.Checked (policy env book) mgr s xs z := by
    apply OptionsPosted.verified base
    rw [balances]
    exact forget ran
  refine ⟨balances,scale,audit,product,?_,?_⟩
  · intro l r loc
    obtain ⟨u,first,_⟩ := PostedHistory.cut ran loc
    exact ⟨u,first,kept scale safe balances first⟩
  intro l x r out loc done active
  obtain ⟨u,w,first,one,rest⟩ := PostedHistory.atCall ran loc done active
  obtain ⟨prior,same⟩ := kept scale safe balances first
  obtain ⟨paid,next,checked,a,route,actor,act,app,_⟩ := advance scale prior same done one
  have before := PostedHistory.preserves (OptionsPosted.At mgr s)
    (OptionsPosted.advance (policy env book) mgr s) ⟨base,.refl _ _,balances⟩ (forget first)
  have suffix := PostedHistory.preserves (OptionsPosted.At mgr w)
    (OptionsPosted.advance (policy env book) mgr w)
    ⟨app.preserved before.ready,.refl _ _,paid⟩ (forget rest)
  exact ⟨u,w,a,route,actor,act,first,one,app,signed (audit.calls _ _ _ _ loc done active) app,
    prior,next,same,paid,checked,suffix.history⟩

def exercise (name : String) :=
  name = Route.shout.name ∨ name = Route.outperformance.name ∨ name = Route.expired.name

private theorem action {d : PostedHistory.Policy n} (app : Applied d mgr u x w a route actor act)
    (root : exercise x.inv.entry.name) :
    ∃ k path, act = .exercise k path ∧ OptionsPosted.PositionId mgr a.ticket k := by
  have fields := app.fields
  rw [app.entry] at root
  have which : route = .shout ∨ route = .outperformance ∨ route = .expired := by
    unfold exercise at root
    cases route <;> revert root <;> decide +kernel
  rcases which with rfl | rfl | rfl <;> cases act <;> try contradiction
  all_goals
    rename_i k path
    cases path <;> try contradiction
    exact ⟨_,_,rfl,fields⟩

/-- For every posted early or expiry exercise, the signed identifier
    resolves to the position whose buyer actually receives the payment.
    Request replay under a signing alias and a new exercise against the
    closed position are separate exclusions. -/
theorem settlement (ok : Result chain net env inputs guard start last xs vs sc mgr book s z)
    (loc : xs = l ++ .invoke x :: r)
    (done : Ledger.run x.inv.auth (ledger start.native.balances l) x.inv.ops = some out)
    (active : x.inv.ops ≠ []) (root : exercise x.inv.entry.name) :
    ∃ u w a route actor k path pos payment,
      Applied (policy env book) mgr u x w a route actor (.exercise k path) ∧
      Signed chain net env inputs guard start last xs l r vs x out a ∧
      OptionsPosted.PositionId mgr a.ticket k ∧ u.cash.book.positions k = some pos ∧
      x.inv.ops = [⟨mgr.config.asset,.transfer mgr.config.factory pos.buyer payment⟩] ∧
      LedgerScale.AtScale (sc mgr.config.asset) payment ∧
      LedgerScale.AtScale (sc mgr.config.asset) (pos.locked - payment) ∧
      w.cash.book.positions k = some {pos with closed := true,paid := payment,locked := 0} ∧
      SharedSafety.Protected xs a.ticket.key ∧
      PrincipalPrivacy.Protected guard.toSelection (events xs) a.ticket.request.body ∧
      (∀ b ∈ posted out r, ∀ j q, b.tag = some (j,q) → pop.verification j = pop.verification a.ticket.key →
        q ≠ a.ticket.request) ∧
      (∀ ticket who next, OptionsPosted.plan mgr z ticket who (.exercise k next) = none) := by
  obtain ⟨u,w,a,route,actor,i,first,_,app,proof,safe,_,_,_,_,later⟩ :=
    ok.calls _ _ _ _ loc done active
  obtain ⟨k,path,rfl,position⟩ := action app root
  obtain ⟨_,pos,payment,seen,amount,remaining,ops,_⟩ := OptionsScale.posted app safe ok.scale
  obtain ⟨key,_,body⟩ := hidden loc proof
  have before := forget first
  rw [← ok.balances] at before
  obtain ⟨other,prior,_,atPrefix⟩ := ok.product.every l (.invoke x :: r) loc
  cases Option.some.inj (prior.symm.trans before)
  have initial := atPrefix.ready
  refine ⟨u,w,a,route,actor,k,path,pos,payment,app,proof,position,seen,ops,amount,remaining,
    ?_,key,body,fun b mem j q tag same => (no_reuse proof mem tag same).1,
    ShoutPosted.no_replay app initial later⟩
  obtain ⟨other,f,msg,found,_,_,_,_,_,_,_,_,_,transfer,closed,_⟩ := app.settlement initial
  cases Option.some.inj (found.symm.trans seen)
  have eq := transfer.symm.trans ops
  simp only [List.cons.injEq,Ledger.Op.mk.injEq,Ledger.Action.transfer.injEq] at eq
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := eq
  exact closed

end SoraSwap.OptionsPrivacy

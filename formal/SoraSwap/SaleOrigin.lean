/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SalePosted

/-!
Trace a recorded allocation back to the actual signed purchase that
created it. Connect collection, an explicit lifecycle close and subsequent
payouts without assuming an independently supplied allocation journal at
the second opening. The close and its authorization are trusted inputs.
-/
namespace SoraSwap.SaleOrigin
open PostedHistory (Policy Batch batch posted scan cut scan_append)
open MultiSigner (Step ledger Call)
open SalePosted
open SaleTickets.Projection (Row issue put advance)
open SaleCustody.Projection (config)
open AssetPermit (Approval)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {xs : List (Step p n)}

/-- Find an actual committing invocation where a property changes
    from false to true. The split includes observations and failed calls. -/
theorem crossing {α : Type} {f : α → Batch n → Option α} {s : Ledger.State n} {a z : α}
    (P : α → Prop) (ok : scan f a (posted s xs) = some z) (before : ¬ P a) (after : P z) :
    ∃ l x r t u v, xs = l ++ .invoke x :: r ∧
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ [] ∧
      scan f a (posted s l) = some u ∧ f u (batch x) = some v ∧ ¬ P u ∧ P v := by
  induction xs generalizing a s with
  | nil =>
    cases ok
    contradiction
  | cons y ys ih =>
    obtain ⟨m,first,rest⟩ := cut ok (show y :: ys = [y] ++ ys from rfl)
    by_cases flag : P m
    · have ne : a ≠ m := fun h => before (h.symm ▸ flag)
      have nonempty : posted s [y] ≠ [] := by
        intro h
        rw [h,scan] at first
        exact ne (Option.some.inj first)
      cases y with
      | observe e =>
        apply False.elim
        apply nonempty
        cases e with
        | send j event => cases event <;> rfl
        | _ => rfl
      | invoke x =>
        change (EffectAudit.batches s [.invoke x]).map batch ≠ [] at nonempty
        have active : ∃ t, Ledger.run x.inv.auth s x.inv.ops = some t ∧ x.inv.ops ≠ [] := by
          cases ran : Ledger.run x.inv.auth s x.inv.ops with
          | none => simp [EffectAudit.batches,ran] at nonempty
          | some t =>
            refine ⟨t,rfl,?_⟩
            intro h
            simp [EffectAudit.batches,Ledger.run,h] at nonempty
        obtain ⟨t,ran,used⟩ := active
        have one : posted (p := p) s [.invoke x] = [batch x] := by
          change (EffectAudit.batches s [.invoke x]).map batch = _
          simp [EffectAudit.batches,ran,used]
        rw [one,scan] at first
        obtain ⟨v,paid,eq⟩ := Option.bind_eq_some_iff.mp first
        cases eq
        exact ⟨[],x,ys,t,a,m,rfl,ran,used,rfl,paid,before,flag⟩
    · obtain ⟨l,x,r,t,u,v,eq,ran,used,pre,paid,h,j⟩ := ih rest flag
      have state : ledger s ([y] ++ l) = ledger (ledger s [y]) l := by cases y <;> rfl
      exact ⟨[y] ++ l,x,r,t,u,v,by rw [eq]; rfl,by rw [state]; exact ran,used,
        by rw [PostedHistory.append,scan_append,first]; exact pre,paid,h,j⟩

variable {d : Policy n} {c : Manager n} {s v z start : State n} {key : Nat} {u : Row n}
  {x : Call n} {a : Approval n} {r : Route} {actor : Fin n} {i : Action}

theorem born (app : Applied d c s x v a r actor i) (absent : s.tickets key = none)
    (found : v.tickets key = some u) :
    ∃ id amount, r = .buy ∧ i = .buy id key amount ∧
      u = issue (c.factory.terms id) id actor amount ∧
      x.inv.ops = leg (c.factory.terms id).payment actor (c.factory.terms id).factory amount := by
  have fields := app.fields
  generalize ops : x.inv.ops = lines
  have effect := app.effect
  rw [ops] at effect
  cases effect with
  | create | deposit | withdraw =>
    change s.tickets key = some u at found
    rw [absent] at found
    contradiction
  | @pay k q refund b l sale _ prior _ _ _ _ _ =>
    by_cases eq : key = k
    · subst k; rw [absent] at prior; contradiction
    · simp [released,put,eq,absent] at found
  | @buy id k q _ _ _ _ _ _ =>
    by_cases eq : key = k
    · subst k
      have path : r = .buy := by cases r <;> first | rfl | contradiction
      exact ⟨id,q,path,rfl,by simpa [bought,put] using (Eq.symm found),rfl⟩
    · simp [bought,put,eq,absent] at found

/-- A concrete payment, including the pre-state reached by this prefix.
    Amounts use atomic units. This is a witness, never a new log to retain. -/
def Funded (d : Policy n) (c : Manager n) (start : State n) (xs : List (Step p n))
    (key : Nat) (b : SaleTickets.Projection.Allocation n) :=
  ∃ l x r, ∃ s v : State n, ∃ a,
    xs = l ++ .invoke x :: r ∧ s.ledger = ledger start.ledger l ∧
    scan (step d c) start (posted start.ledger l) = some s ∧
    Applied d c s x v a .buy b.buyer (.buy b.sale key b.paid) ∧
    s.tickets key = none ∧
    v.tickets key = some ⟨b,0,false⟩ ∧
    0 < b.bought ∧ 0 < b.paid ∧
    let t := c.factory.terms b.sale
    x.inv.ops = leg t.payment b.buyer c.factory.account b.paid ∧
    Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger ∧
    v.ledger.balance t.payment b.buyer + b.paid = s.ledger.balance t.payment b.buyer ∧
    v.ledger.balance t.payment c.factory.account = s.ledger.balance t.payment c.factory.account + b.paid

theorem origin (initial : Ready c start)
    (run : scan (step d c) start (posted start.ledger xs) = some z)
    (absent : start.tickets key = none) (found : z.tickets key = some u) :
    Funded d c start xs key u.original := by
  obtain ⟨l,x,r,t,s,v,split,ran,active,first,one,empty,present⟩ :=
    crossing (fun k => (k.tickets key).isSome = true) run (by simp [absent]) (by simp [found])
  have check := verified initial run
  obtain ⟨s',v',a,route,actor,i,h,g,_,pre,post,app,kept⟩ := check.each l x r t split ran active
  cases Option.some.inj (h.symm.trans first)
  cases Option.some.inj (g.symm.trans one)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp present
  have missing := Option.isNone_iff_eq_none.mp (by simpa using empty : (s.tickets key).isNone = true)
  obtain ⟨id,q,rfl,rfl,rfl,ops⟩ := born app missing hb
  obtain ⟨w,hw,same,_⟩ := kept.tickets key _ hb
  rw [found] at hw
  cases hw
  rw [same]
  obtain ⟨_,_,_,_,bought,debit,credit⟩ := app.effect.purchased pre.ready
  obtain ⟨j,hist⟩ := post.ready.allocations
  have positive := (SaleTickets.rights hist hb).issued.positive
  have known : id ∈ s.names := by
    have eff := app.effect
    generalize x.inv.ops = lines at eff
    cases eff with | buy _ known _ _ => exact known
  rw [(pre.ready.pool.rows _ known).1] at ops
  exact ⟨l,x,r,s,v,a,split,pre.ledger,first,app,missing,hb,bought,positive,ops,
    by rw [pre.ledger,post.ledger]; exact ran,debit,credit⟩

theorem after_claim {now : Nat} {ops : List (Ledger.Op n)}
    (call : Effect c s actor now (.pay key false) v ops) (init : Ready c s)
    (later : Retained v z) {who : Fin n} {h : Nat} {w : State n} {ys : List (Ledger.Op n)} :
    ¬ Effect c z who h (.pay key true) w ys := by
  obtain ⟨b,q,_,seen,_,paid,_⟩ := call.payment init
  obtain ⟨a,hit,_,le,_⟩ := later.tickets key _ seen
  have positive := paid.positive
  change b.claimed + q ≤ a.claimed at le
  have used : a.claimed ≠ 0 := by omega
  intro again
  cases again with
  | @pay _ _ _ row _ _ _ prior _ _ _ _ ok =>
    have eq : row = a := Option.some.inj (prior.symm.trans hit)
    subst row
    unfold SalePayout.Projection.payout at ok
    split at ok
    · simp [request,SaleTickets.Projection.select,SalePayout.Projection.amount,used] at ok
    · contradiction

/-- After a close this manager retains all signed-field mappings and the
    same asset and account configuration. Heights and grants can advance. -/
def release (c : Manager n) (now : AssetIntent.Ticket → Nat)
    (grant : AssetIntent.Ticket → Bool) : Manager n :=
  {c with collecting := false, now := now, assetOps := grant}

def closed (s : State n) (time : Nat) (book : SaleLifecycle.Projection.Book) : State n :=
  {s with sales := book,slot := time}

structure Close (c : Manager n) (s : State n) (time : Nat)
    (book : SaleLifecycle.Projection.Book) : Prop where
  monotone : s.slot ≤ time
  authorized : ∃ caller id byOwner,
    SaleLifecycle.Projection.request (config c.factory) time caller id byOwner s.sales = some book

variable {time : Nat} {book : SaleLifecycle.Projection.Book}
  {now : AssetIntent.Ticket → Nat} {grant : AssetIntent.Ticket → Bool}

theorem bridge (init : Ready c s) (collecting : c.collecting = true) (done : Close c s time book) :
    Ready (release c now grant) (closed s time book) ∧ Retained s (closed s time book) := by
  obtain ⟨later,_,_,_,ok⟩ := done
  have trace := SalePair.Projection.History.close (init.collection collecting) ok
  exact ⟨⟨init.backed,SalePayout.start (trace.safe init.backed),by simp [release],init.allocations⟩,
    later,(Retained.refl s).sales,(Retained.refl s).tickets⟩

theorem distribution {after : Policy n} {ys : List (Step p n)}
    (init : Ready c start) (collecting : c.collecting = true)
    (run : scan (step d c) start (posted start.ledger xs) = some s)
    (done : Close c s time book)
    (pay : scan (step after (release c now grant)) (closed s time book) (posted s.ledger ys) = some z) :
    Checked after (release c now grant) (closed s time book) ys z ∧
    Retained start z ∧
    (∀ key u, start.tickets key = none → z.tickets key = some u →
      Funded d c start xs key u.original) := by
  have before := (verified init run).closing
  obtain ⟨ready,kept⟩ := bridge (now := now) (grant := grant) before.ready collecting done
  have receipt := verified ready pay
  refine ⟨receipt,before.retained.trans (kept.trans receipt.closing.retained),?_⟩
  intro k b absent seen
  have existsAtClose : (s.tickets k).isSome = true := by
    cases h : s.tickets k with
    | some q => rfl
    | none =>
      have charge := origin ready pay (key := k) h seen
      obtain ⟨_,x,_,_,_,_,_,_,_,app,_⟩ := charge
      have effect := app.effect
      generalize x.inv.ops = lines at effect
      cases effect with | buy mode _ _ _ => contradiction
  obtain ⟨u,found⟩ := Option.isSome_iff_exists.mp existsAtClose
  obtain ⟨w,hw,eq,_⟩ := (kept.trans receipt.closing.retained).tickets _ _ found
  rw [seen] at hw
  cases hw
  rw [eq]
  exact origin init run absent found

theorem refund {ts : Nat} {ops : List (Ledger.Op n)}
    (call : Effect c s actor ts (.pay key true) v ops) (initial : Ready c s)
    (found : s.tickets key = some u) :
    let asset := (c.factory.terms u.original.sale).payment
    actor = u.original.buyer ∧
    ops = leg asset c.factory.account actor u.original.paid ∧
    v.ledger.balance asset actor = s.ledger.balance asset actor + u.original.paid ∧
    v.ledger.balance asset c.factory.account + u.original.paid = s.ledger.balance asset c.factory.account := by
  cases call with
  | @pay _ k _ b l sale _ present known located window _ ok =>
    have eq : b = u := Option.some.inj (present.symm.trans found)
    subst b
    have paid := SalePayout.paid (initial.pool.rows _ known).2 (located.slot true) window.1 window.2 trivial ok
    have vault := (initial.pool.rows _ known).1
    have amount : k = u.original.paid := by
      unfold SalePayout.Projection.payout at ok
      split at ok
      · simp only [bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨⟨a,value⟩,plan,_,_,_,_,rfl⟩ := ok
        cases flag : u.refunded <;>
          simp [request,SaleTickets.Projection.select,SalePayout.Projection.amount,flag] at plan <;> grind
      · contradiction
    subst k
    have debit := paid.debit (c.factory.terms u.original.sale).payment
    simp only [request,SaleTickets.Projection.select,ite_true,SalePayout.Projection.asset,vault] at debit
    refine ⟨paid.authorized,?_,paid.credit,debit⟩
    simp only [payoutOps,vault]; rfl

/-- Every posted refund under a fresh key reverses the actual buyer's
    entire debit in the payment asset. Other payments can be interleaved
    in either interval. No equality of the buyer's net balance is needed. -/
theorem reversal {after : Policy n} {ys l tail : List (Step p n)} {out : Ledger.State n}
    (init : Ready c start) (collecting : c.collecting = true)
    (run : scan (step d c) start (posted start.ledger xs) = some s)
    (done : Close c s time book)
    (pay : scan (step after (release c now grant)) (closed s time book) (posted s.ledger ys) = some z)
    (split : ys = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger s.ledger l) x.inv.ops = some out) (used : x.inv.ops ≠ [])
    (method : x.inv.entry.name = Route.refund.name) (empty : ∀ k, start.tickets k = none) :
    ∃ k b a pre post, Funded d c start xs k b ∧
      scan (step after (release c now grant)) (closed s time book) (posted s.ledger l) = some pre ∧
      (∃ row, pre.tickets k = some row ∧ row.original = b) ∧
      Applied after (release c now grant) pre x post a .refund b.buyer (.pay k true) ∧
      pre.ledger = ledger s.ledger l ∧ post.ledger = out ∧
      Retained post z ∧
      let asset := (c.factory.terms b.sale).payment
      x.inv.ops = leg asset c.factory.account b.buyer b.paid ∧
      out.balance asset b.buyer = (ledger s.ledger l).balance asset b.buyer + b.paid ∧
      out.balance asset c.factory.account + b.paid = (ledger s.ledger l).balance asset c.factory.account ∧
      ∀ who h w ops flag, ¬ Effect (release c now grant) z who h (.pay k flag) w ops := by
  obtain ⟨checked,_,_⟩ := distribution init collecting run done pay
  obtain ⟨pre,post,a,route,actor,i,first,_,_,before,afterPay,app,retained⟩ :=
    checked.each l x tail out split ran used
  have name := app.entry.symm.trans method
  have path : route = .refund := by cases route <;> first | rfl | contradiction
  subst route
  have fields := app.fields
  have kind : ∃ k, i = .pay k true := by
    cases i with
    | pay k flag => cases flag <;> first | contradiction | exact ⟨k,rfl⟩
    | _ => contradiction
  obtain ⟨k,rfl⟩ := kind
  obtain ⟨u,_,found,_⟩ := app.effect.payment before.ready
  obtain ⟨who,ops,credit,debit⟩ := refund app.effect before.ready found
  subst actor
  have paid := (distribution init collecting run done first).2.2 k u (empty k) found
  refine ⟨k,u.original,a,pre,post,paid,first,⟨u,found,rfl⟩,app,before.ledger,afterPay.ledger,retained,ops,?_,?_,?_⟩
  · rw [← afterPay.ledger]
    change _ = (ledger (closed s time book).ledger l).balance _ _ + _
    rw [← before.ledger]
    exact credit
  · rw [← afterPay.ledger]
    change _ = (ledger (closed s time book).ledger l).balance _ _
    rw [← before.ledger]
    exact debit
  · intro who h w ops flag
    exact app.effect.after_refund before.ready retained

end SoraSwap.SaleOrigin

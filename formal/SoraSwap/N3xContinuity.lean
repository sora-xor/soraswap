/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory
import SoraSwap.N3xIntent

/-!
One initialized hub between configuration changes. Reconstruct the book
from the previous plan after every committed payment. The independent
snapshot must agree in full, including fees, custody and tolerance.
Other contracts can move assets, even n3x tokens, when they leave every
vault balance and the n3x supply alone. See NativeContinuity for the
separate check over invocations with no posted instructions.
-/
namespace SoraSwap.N3xContinuity
open N3xExecution (Invariant collected)
open N3xExecution.Projection
open N3xIntent (Route Priced Settlement route price)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff scan batch posted)
open MultiSigner (Step Call ledger)

deriving instance DecidableEq for N3x.Leg
deriving instance DecidableEq for N3x.State
deriving instance DecidableEq for Book

structure Hub (n : Nat) where
  address : String
  config : Config n
  context : Ticket → Context n
  expected : Ticket → Book

structure Cursor where
  book : Book
  paid : Nat

variable {n : Nat} {p : SignerTimeline.Population}
  {d : Policy n} {h : Hub n} {u v z : Cursor} {s t : Ledger.State n}
  {x : Call n} {xs l r : List (Step p n)} {b : Batch n}

def Hub.quote (h : Hub n) (a : Ticket) : N3xIntent.Snapshot n :=
  ⟨h.config,h.context a,h.expected a⟩

def Hub.live (h : Hub n) (a : Ticket) (u : Cursor) (auth : Ledger.Admit n) :
    N3xIntent.Snapshot n :=
  ⟨h.config,{h.context a with auth},u.book⟩

def stable (name : String) : Bool :=
  decide (name ≠ "n3x.n3x_hub.hajimari" ∧ name ≠ "n3x.n3x_hub.set_target_tolerance_bps")

def separate (h : Hub n) (op : Ledger.Op n) : Bool :=
  let vault := h.config.hub.vault
  decide (Ledger.debit vault op.action = 0 ∧ Ledger.credit vault op.action = 0 ∧
    (op.asset = h.config.hub.token → Ledger.issued op.action = 0 ∧
      Ledger.destroyed op.action = 0 ∧ op.action ≠ .registerOnce))

def fee (h : Hub n) (b : Batch n) : Nat :=
  if b.name = Route.claim.name then
    (b.ops.map (fun o => Ledger.debit h.config.hub.vault o.action)).sum
  else 0

def step (d : Policy n) (h : Hub n) (u : Cursor) (b : Batch n) : Option Cursor :=
  match route b.name with
  | none => if stable b.name && b.ops.all (separate h) then some u else none
  | some route => do
    let a ← lookup d b
    if a.ticket.address = h.address ∧ h.expected a.ticket = u.book then
      let (_,plan) ← price ⟨h.config,h.context a.ticket,u.book⟩ route d.users d.resolve a.ticket
      if plan.ops = b.ops then some ⟨plan.book,u.paid + fee h b⟩ else none
    else none

def Valid (h : Hub n) (u : Cursor) (s : Ledger.State n) :=
  Invariant h.config u.book s u.paid

theorem isolated {ops : List (Ledger.Op n)} {auth : Ledger.Admit n}
    (outside : ops.all (separate h) = true)
    (ran : Ledger.run auth s ops = some t) :
    (∀ a, t.balance a h.config.hub.vault = s.balance a h.config.hub.vault) ∧
      t.supply h.config.hub.token = s.supply h.config.hub.token := by
  induction ops generalizing s with
  | nil => cases ran; exact ⟨fun _ => rfl,rfl⟩
  | cons o ops ih =>
    obtain ⟨m,done,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨safe,tail⟩ := Bool.and_eq_true_iff.mp outside
    obtain ⟨zero,noCredit,token⟩ := of_decide_eq_true safe
    obtain ⟨held,supply⟩ := ih tail rest
    obtain ⟨_,balances,total⟩ := Ledger.exact_step done
    constructor
    · intro a
      rw [held]
      by_cases eq : a = o.asset
      · simpa [eq,zero,noCredit] using (balances h.config.hub.vault).2
      · exact congrFun (Ledger.frame done a eq).2.2 _
    · rw [supply]
      by_cases eq : h.config.hub.token = o.asset
      · obtain ⟨noMint,noBurn,_⟩ := token eq.symm
        simpa [eq,noMint,noBurn] using total
      · exact (Ledger.frame done _ eq).2.1

theorem preserved (start : Valid h u s)
    (outside : x.inv.ops.all (separate h) = true)
    (ran : Ledger.run x.inv.auth s x.inv.ops = some t) : Valid h u t := by
  obtain ⟨held,supply⟩ := isolated outside ran
  exact ⟨⟨start.custody.valid,supply.trans start.custody.supply,
    fun a => (held a).trans (start.custody.balance a)⟩,start.tolerance,start.fees⟩

/-- Bind the paid fee counter to observed transfers, independently of
    the transition's return value. -/
theorem counted {a : Ticket} {auth : Ledger.Admit n} {i : Input n} {plan : Plan n}
    {r : Route} (name : b.name = r.name)
    (priced : Priced (h.live a u auth) r d.users d.resolve a i plan)
    (same : plan.ops = b.ops) :
    collected i plan = fee h b := by
  have fields := priced.fields
  have prepared := priced.prepared
  cases r <;> cases i <;> try contradiction
  · rw [fee,name,ite_eq_right (by decide)]; rfl
  · rw [fee,name,ite_eq_right (by decide)]; rfl
  · simp only [prepare] at prepared
    split at prepared
    · cases prepared
      have leg (asset amount : Nat) (who : Fin n) :
          ((N3xLedger.move asset h.config.hub.vault who amount).map
            (fun o => Ledger.debit h.config.hub.vault o.action)).sum = amount := by
        cases amount <;> simp [N3xLedger.move,Ledger.debit]
      simp only [fee,name,ite_true,← same,Hub.live,claimPlan,N3xLedger.send,
        List.map_append,List.sum_append,leg,collected,Option.getD_some,reserves]
    · contradiction

structure Applied (d : Policy n) (h : Hub n) (u v : Cursor) (x : Call n)
    (s t : Ledger.State n) (route : Route) (a : Approval n) (i : Input n) (plan : Plan n) : Prop where
  approved : Approved d (batch x) a
  address : a.ticket.address = h.address
  opening : h.expected a.ticket = u.book
  priced : Priced (h.live a.ticket u x.inv.auth) route d.users d.resolve a.ticket i plan
  parsed : N3xIntent.read d.resolve a.ticket route = some i
  ordered : plan.ops = x.inv.ops
  settlement : Settlement (h.live a.ticket u x.inv.auth) i plan s t
  closing : v = ⟨plan.book,u.paid + collected i plan⟩

theorem applied {route : Route}
    (ok : step d h u (batch x) = some v)
    (ran : Ledger.run x.inv.auth s x.inv.ops = some t)
    (name : x.inv.entry.name = route.name) :
    ∃ a i plan, Applied d h u v x s t route a i plan := by
  have label : (batch x).name = route.name := name
  rw [step,label,N3xIntent.named] at ok
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · rename_i seen
    obtain ⟨⟨i,plan⟩,quote,last⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at last
    split at last
    · rename_i eq
      cases last
      have q := N3xIntent.priced quote
      have exactQuote : Priced (h.live a.ticket u x.inv.auth) route d.users d.resolve
          a.ticket i plan := by
        refine ⟨q.signature,q.trader,q.fields,?_⟩
        cases i <;> exact q.prepared
      refine ⟨a,i,plan,lookup_iff.mp look,seen.1,seen.2,exactQuote,?_,eq,
        exactQuote.settled (by rw [eq]; exact ran),by rw [counted label exactQuote eq]⟩
      unfold N3xIntent.price at quote
      split at quote
      · obtain ⟨_,read,more⟩ := Option.bind_eq_some_iff.mp quote
        obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp more
        cases result
        exact read
      contradiction
    · contradiction
  · contradiction

theorem advance (d : Policy n) (h : Hub n) (u v : Cursor) (x : Call n)
    (s t : Ledger.State n) (start : Valid h u s) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth s x.inv.ops = some t) (ok : step d h u (batch x) = some v) :
    Valid h v t := by
  cases sel : route (batch x).name with
  | none =>
    simp only [step,sel] at ok
    split at ok
    · rename_i pass
      cases ok
      exact preserved start (Bool.and_eq_true_iff.mp pass).2 ran
    · contradiction
  | some route =>
    have name : route.name = (batch x).name :=
      by have yes := List.find?_some sel; exact of_decide_eq_true yes
    obtain ⟨a,i,plan,result⟩ := applied ok ran name.symm
    rw [result.closing]
    exact result.settlement.advances _ start

theorem total {bs : List (Batch n)} (ok : scan (step d h) u bs = some z) :
    z.paid = u.paid + (bs.map (fee h)).sum := by
  induction bs generalizing u with
  | nil => cases ok; simp
  | cons b bs ih =>
    obtain ⟨v,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    suffices counted : v.paid = u.paid + fee h b by
      rw [ih rest,counted,List.map_cons,List.sum_cons,Nat.add_assoc]
    rw [step] at one
    split at one
    · rename_i sel
      split at one
      · cases one
        have diff : b.name ≠ Route.claim.name := by
          intro eq
          rw [eq,N3xIntent.named] at sel
          contradiction
        simp [fee,diff]
      · contradiction
    · obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp one
      split at rest
      · obtain ⟨⟨i,plan⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest
        dsimp only at last
        split at last
        · cases last; rfl
        · contradiction
      · contradiction

/-- Every prefix uses the exact same policy and opening book. Even
    if the same amounts would have been paid from a different state,
    the record must match the state reached at its own position. -/
structure Checked (d : Policy n) (h : Hub n) (u : Cursor) (s : Ledger.State n)
    (xs : List (Step p n)) (z : Cursor) : Prop where
  final : Valid h z (ledger s xs)
  reconciled : u.paid + ((posted s xs).map (fee h)).sum + reserves z.book =
    z.book.mintFees + z.book.redeemFees
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d h) u (posted s l) = some v ∧
      scan (step d h) v (posted (ledger s l) r) = some z ∧ Valid h v (ledger s l) ∧
      v.paid = u.paid + ((posted s l).map (fee h)).sum ∧
      ∀ w, scan (step d h) u (posted s l) = some w → w = v
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∀ route : Route, x.inv.entry.name = route.name →
    ∃ before after a i plan, scan (step d h) u (posted s l) = some before ∧
      step d h before (batch x) = some after ∧ scan (step d h) after (posted t r) = some z ∧
      Valid h before (ledger s l) ∧ Valid h after t ∧
      Applied d h before after x (ledger s l) t route a i plan

theorem verified (initial : Valid h u s) (ok : scan (step d h) u (posted s xs) = some z) :
    Checked d h u s xs z := by
  have keep := fun {ys : List (Step p n)} {w : Cursor}
      (eq : scan (step d h) u (posted s ys) = some w) =>
    PostedHistory.preserves (Valid h) (advance d h) initial eq
  have balance := (keep ok).fees
  rw [total ok] at balance
  refine ⟨keep ok,balance,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first,total first,fun _ eq => Option.some.inj (eq.symm.trans first)⟩
  · intro l x r t split ran active route name
    obtain ⟨a,b,first,one,last⟩ := PostedHistory.atCall ok split ran active
    obtain ⟨approval,i,plan,ap⟩ := applied one ran name
    exact ⟨a,b,approval,i,plan,first,one,last,keep first,
      advance d h _ _ _ _ _ (keep first) active ran one,ap⟩

end SoraSwap.N3xContinuity

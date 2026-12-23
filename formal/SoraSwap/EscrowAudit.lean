/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowCash
import SoraSwap.PostedBook

/-!
A closed history for one conditional escrow or one intent router.
Accepted replay reconstructs every nonempty committed batch. The
additional signature audit makes each request usable only once.
For a given asset the unused body allowance splits into unused requests
and the difference due to fill asset selection and self-fills.
-/
namespace SoraSwap.EscrowAudit

open Ledger (Asset)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open EscrowPosted (Manager State Ready At step allowed)
open EscrowTerms (limit cap)
open EscrowCash (rebuild payout)
open Accounting (sumFor)
open PostedHistory (Policy Batch posted scan)
open PostedBook (Exact flow used remainder)
open RequestBook (Ticket body)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {s z : State n}
  {xs l r : List (Step p n)} {b : Batch n} {w : Fin n} {allow : EffectAudit.Permits n}

theorem reconstruct (initial : Ready c s)
    (ok : scan (step d c) s (posted s.ledger xs) = some z)
    (hit : b ∈ posted s.ledger xs) :
    allowed c b.name = true ∧
    ∃ t, b.tag = some t ∧ rebuild d c z t = some b.ops ∧
      ∀ w, w ≠ c.config.custody → ∀ coin,
        sumFor coin (Ledger.debit w) b.ops = cap d c z w coin (body t) ∧
        sumFor coin (Ledger.credit w) b.ops = payout d c z w coin t := by
  obtain ⟨l,x,r,out,split,rfl,ran,active⟩ := EdHistory.occurrence hit
  obtain ⟨_,_,a,route,_,_,_,_,_,_,_,_,_,app,later⟩ :=
    (EscrowPosted.verified initial ok).each l x r out split ran active
  obtain ⟨req,_,tag,cash⟩ := EscrowCash.checked (z := z) app later
  refine ⟨?_,(a.ticket.key,req.val),by simp [PostedHistory.batch,tag],cash.restored,
    fun w away coin => cash.gross w coin away⟩
  simp [allowed,PostedHistory.batch,app.entry,EscrowPosted.named,app.venue]

theorem ordered (initial : Ready c s)
    (ok : scan (step d c) s (posted s.ledger xs) = some z)
    (away : w ≠ c.config.custody) (coin : Asset) :
    Exact (allowed c) (Ledger.debit w) coin (posted s.ledger xs) (cap d c z w coin ∘ body) ∧
    Exact (allowed c) (Ledger.credit w) coin (posted s.ledger xs) (payout d c z w coin) := by
  constructor <;> intro b hit _ <;>
    obtain ⟨_,t,tag,_,gross⟩ := reconstruct initial ok hit
  · exact ⟨t,tag,(gross w away coin).1⟩
  exact ⟨t,tag,(gross w away coin).2⟩

def unused (d : Policy n) (c : Manager n) (z : State n) (w : Fin n) (coin : Asset)
    (ticket : Ticket) :=
  limit d c w coin (body ticket) - cap d c z w coin (body ticket)

theorem split_limit (d : Policy n) (c : Manager n) (z : State n) (w : Fin n) (coin : Asset)
    (ts : List Ticket) :
    (ts.map (limit d c w coin ∘ body)).sum =
      (ts.map (cap d c z w coin ∘ body)).sum + (ts.map (unused d c z w coin)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have := EscrowTerms.bounded d c z w coin (body t)
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,unused,ih]
    omega

def Bounds (d : Policy n) (c : Manager n) (s z : State n) (w : Fin n) (coin : Asset)
    (xs : List (Step p n)) : Prop :=
  let bs := posted s.ledger xs
  let ts := used (allowed c) bs
  let spent := flow (allowed c) (Ledger.debit w) coin bs
  let received := flow (allowed c) (Ledger.credit w) coin bs
  let ceiling := limit d c w coin
  let cost := cap d c z w coin
  spent = (ts.map (cost ∘ body)).sum ∧
  received = (ts.map (payout d c z w coin)).sum ∧
  spent ≤ RequestBook.limit ceiling xs ∧
  RequestBook.limit ceiling xs = spent + (ts.map (unused d c z w coin)).sum +
    remainder (allowed c) s.ledger xs ceiling ∧
  RequestBook.limit cost xs = spent + remainder (allowed c) s.ledger xs cost ∧
  (ledger s.ledger xs).balance coin w + spent = s.ledger.balance coin w + received

theorem bounded (initial : Ready c s)
    (ok : scan (step d c) s (posted s.ledger xs) = some z)
    (audit : EffectAudit.accept d.users s.ledger xs allow = true)
    (away : w ≠ c.config.custody) (coin : Asset) : Bounds d c s z w coin xs := by
  obtain ⟨debits,credits⟩ := ordered initial ok away coin
  have spent := PostedBook.computed debits
  have got := PostedBook.computed credits
  have reconciled := PostedBook.reconcile audit debits
  obtain ⟨once,seen⟩ := PostedBook.observed audit (allowed c)
  have total := RequestBook.reconcile once seen (limit d c w coin)
  rw [split_limit d c z,← spent] at total
  have covered : (posted s.ledger xs).filter (fun b => !allowed c b.name) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hit
    simp [(reconstruct initial ok hit).1]
  refine ⟨spent,got,?_,total,reconciled,?_⟩
  · rw [total]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have balance := PostedBook.balance (allowed c) w coin s.ledger xs
  simpa only [flow,covered,List.map_nil,List.sum_nil,Nat.add_zero] using balance

theorem every (initial : Ready c s)
    (ok : scan (step d c) s (posted s.ledger xs) = some z)
    (audit : EffectAudit.accept d.users s.ledger xs allow = true) (split : xs = l ++ r) :
    ∃ v, scan (step d c) s (posted s.ledger l) = some v ∧
      At c s v (ledger s.ledger l) ∧
      ∀ w, w ≠ c.config.custody → ∀ coin, Bounds d c s v w coin l := by
  subst xs
  obtain ⟨v,first,_,state⟩ := (EscrowPosted.verified initial ok).every l r rfl
  exact ⟨v,first,state,fun _ away => bounded initial first (EffectAudit.accept_prefix audit) away⟩

end SoraSwap.EscrowAudit

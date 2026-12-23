/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xCash
import SoraSwap.PostedBook

/-! Gross hub payments, including mint, redemption and fee recipients.
    External calls are allowed and accounted for separately. -/
namespace SoraSwap.N3xAudit
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open Ledger (Asset State)
open PostedHistory (Policy Batch posted batch scan)
open PostedBook (flow used remainder Exact)
open N3xContinuity (Hub Cursor Valid step)
open N3xTerms (cap decode incoming)
open RequestBook (body Ticket)

variable {n : Nat} {p : Population} {d : Policy n} {h : Hub n} {s : State n}
  {xs l r : List (Step p n)} {w : Fin n} {u z : Cursor} {allow : EffectAudit.Permits n}

def selected (name : String) : Bool := (N3xIntent.route name).isSome

/-- Rebuild the snapshot lookup key from the complete request. The fee
    and redemption calculations read that snapshot, which replay must
    separately validate against the immediately preceding hub book. -/
def payout (d : Policy n) (h : Hub n) (w : Fin n) (coin : Asset) (t : Ticket) : Nat :=
  match WriterBody.restore d.users t.1 t.2, decode d h (body t) with
  | some ticket, some (actor,i) => incoming h ⟨h.expected ticket,0⟩ w coin actor i
  | _, _ => 0

theorem ordered (ok : scan (step d h) u (posted s xs) = some z)
    (away : w ≠ h.config.hub.vault) (coin : Asset) :
    Exact selected (Ledger.debit w) coin (posted s xs) (cap d h w coin ∘ body) ∧
    Exact selected (Ledger.credit w) coin (posted s xs) (payout d h w coin) := by
  have pair (b : Batch n) (hit : b ∈ posted s xs) (yes : selected b.name = true) :
      ∃ t, b.tag = some t ∧
        Accounting.sumFor coin (Ledger.debit w) b.ops = cap d h w coin (body t) ∧
        Accounting.sumFor coin (Ledger.credit w) b.ops = payout d h w coin t := by
    obtain ⟨l,x,r,t,split,rfl,ran,active⟩ := EdHistory.occurrence hit
    obtain ⟨before,after,_,one,_⟩ := PostedHistory.atCall ok split ran active
    obtain ⟨route,found⟩ := Option.isSome_iff_exists.mp yes
    have routeName := List.find?_some found
    have name : x.inv.entry.name = route.name := (of_decide_eq_true routeName).symm
    obtain ⟨a,i,plan,req,app,tag,cash⟩ := N3xCash.checked one ran name
    obtain ⟨spent,got⟩ := cash.gross w coin away
    refine ⟨(a.ticket.key,req.val),by simp [batch,tag],spent,?_⟩
    simp only [payout,body,WriterBody.restored app.approved tag,cash.decoded,app.opening]
    cases i <;> exact got
  constructor
  · intro b hit yes
    obtain ⟨t,tag,cost,_⟩ := pair b hit yes
    exact ⟨t,tag,cost⟩
  intro b hit yes
  obtain ⟨t,tag,_,got⟩ := pair b hit yes
  exact ⟨t,tag,got⟩

def Bounds (d : Policy n) (h : Hub n) (s : State n) (w : Fin n)
    (coin : Asset) (xs : List (Step p n)) : Prop :=
  let bs := posted s xs
  let spent := flow selected (Ledger.debit w) coin bs
  let received := flow selected (Ledger.credit w) coin bs
  let outside := fun name => !selected name
  let costs := cap d h w coin
  let limit := RequestBook.limit costs xs
  spent ≤ limit ∧
  limit = spent + remainder selected s xs costs ∧
  received = ((used selected bs).map (payout d h w coin)).sum ∧
  (ledger s xs).balance coin w + spent + flow outside (Ledger.debit w) coin bs =
    s.balance coin w + received + flow outside (Ledger.credit w) coin bs

theorem bounded (ok : scan (step d h) u (posted s xs) = some z)
    (audit : EffectAudit.accept d.users s xs allow = true)
    (away : w ≠ h.config.hub.vault) (coin : Asset) : Bounds d h s w coin xs := by
  obtain ⟨paid,got⟩ := ordered ok away coin
  have eq := PostedBook.reconcile audit paid
  exact ⟨eq ▸ Nat.le_add_right _ _,eq,PostedBook.computed got,PostedBook.balance selected w coin s xs⟩

theorem every (initial : Valid h u s) (ok : scan (step d h) u (posted s xs) = some z)
    (audit : EffectAudit.accept d.users s xs allow = true) (split : xs = l ++ r) :
    ∃ v, scan (step d h) u (posted s l) = some v ∧ Valid h v (ledger s l) ∧
      v.paid = u.paid + ((posted s l).map (N3xContinuity.fee h)).sum ∧
      ∀ w, w ≠ h.config.hub.vault → ∀ coin, Bounds d h s w coin l := by
  subst xs
  obtain ⟨v,first,_,valid,fees,_⟩ := (N3xContinuity.verified initial ok).every l r rfl
  exact ⟨v,first,valid,fees,fun _ away => bounded first (EffectAudit.accept_prefix audit) away⟩

end SoraSwap.N3xAudit

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xTerms
import SoraSwap.WalletBounds

/-!
For one posted n3x call, match the complete ordered batch to the live
quote and recover the actor and action from the tagged request bytes.
External wallets have exact gross flows even for an overlapping basket.
Comparing only the final balances can hide part of such a payment.
-/
namespace SoraSwap.N3xCash

open N3xExecution.Projection (Input Plan depositPlan burnPlan claimPlan)
open N3xContinuity (Hub Cursor Applied step)
open N3xIntent (Route)
open N3xTerms (outgoing incoming cap decode Distinct)
open AssetPermit (Approval)
open PostedHistory (Policy batch)
open Ledger (Asset State)
open MultiSigner (Call)
open BodyBook (Body)
open Accounting (sumFor)
open WalletBounds (debit credit)

variable {n : Nat} {d : Policy n} {h : Hub n} {u v : Cursor} {x : Call n}
  {s t : State n} {route : Route} {a : Approval n} {i : Input n} {p : Plan n}
  {actor : Fin n} {b : Body}

structure Cash (d : Policy n) (h : Hub n) (u : Cursor) (x : Call n) (s t : State n)
    (b : Body) (actor : Fin n) (i : Input n) : Prop where
  decoded : decode d h b = some (actor,i)
  ran : Ledger.run x.inv.auth s x.inv.ops = some t
  gross : ∀ w coin, w ≠ h.config.hub.vault →
    sumFor coin (Ledger.debit w) x.inv.ops = cap d h w coin b ∧
    sumFor coin (Ledger.credit w) x.inv.ops = incoming h u w coin actor i

theorem flows (app : Applied d h u v x s t route a i p)
    (w : Fin n) (coin : Asset) (away : w ≠ h.config.hub.vault) :
    sumFor coin (Ledger.debit w) x.inv.ops =
      outgoing h w coin (h.context a.ticket).actor i ∧
    sumFor coin (Ledger.credit w) x.inv.ops =
      incoming h u w coin (h.context a.ticket).actor i := by
  have outcome := app.settlement.outcome
  rw [← app.ordered]
  cases i with
  | deposit x y z =>
    rw [outcome.1]
    simp only [depositPlan,N3xLedger.append,N3xLedger.outFlow,N3xLedger.inFlow]
    simp [N3xContinuity.Hub.live,sumFor,Ledger.debit,Ledger.credit,outgoing,incoming,away]
    rfl
  | burn q =>
    rw [outcome.1]
    simp only [burnPlan,N3xLedger.append,N3xLedger.outFlow,N3xLedger.inFlow]
    simp [N3xContinuity.Hub.live,sumFor,Ledger.debit,Ledger.credit,outgoing,incoming,away]
    rfl
  | claimFees recipient =>
    rw [outcome.1]
    simp [claimPlan,N3xLedger.outFlow,N3xLedger.inFlow,N3xContinuity.Hub.live,outgoing,incoming,away]
  | tolerance => contradiction

theorem checked (ok : step d h u (batch x) = some v)
    (ran : Ledger.run x.inv.auth s x.inv.ops = some t)
    (name : x.inv.entry.name = route.name) :
    ∃ a i plan req, Applied d h u v x s t route a i plan ∧
      x.tag = some (a.ticket.key,req) ∧
      Cash d h u x s t (a.ticket.key,req.val.body) (h.context a.ticket).actor i := by
  obtain ⟨a,i,p,app⟩ := N3xContinuity.applied ok ran name
  obtain ⟨req,tag,_,root,body⟩ := WriterBody.recovered app.approved
  have decoded : decode d h (a.ticket.key,req.val.body) = some ((h.context a.ticket).actor,i) :=
    N3xTerms.decoded body app.address app.priced.trader (root.trans name) app.parsed
  refine ⟨a,i,p,req,app,tag,decoded,ran,?_⟩
  intro w coin away
  rw [cap,decoded]
  exact flows app w coin away

theorem Cash.balance (cash : Cash d h u x s t b actor i)
    (w : Fin n) (coin : Asset) (away : w ≠ h.config.hub.vault) :
    t.balance coin w + cap d h w coin b =
      s.balance coin w + incoming h u w coin actor i := by
  obtain ⟨spent,got⟩ := cash.gross w coin away
  rw [← spent,← got]
  exact (Accounting.exact_batch coin w cash.ran).1

theorem Cash.net (cash : Cash d h u x s t b actor i)
    (w : Fin n) (coin : Asset) (away : w ≠ h.config.hub.vault) :
    debit s t w coin = cap d h w coin b - incoming h u w coin actor i ∧
    credit s t w coin = incoming h u w coin actor i - cap d h w coin b := by
  have := cash.balance w coin away
  unfold debit credit
  omega

theorem Cash.bounds (cash : Cash d h u x s t b actor i)
    (w : Fin n) (coin : Asset) (away : w ≠ h.config.hub.vault) :
    debit s t w coin ≤ cap d h w coin b ∧
    credit s t w coin ≤ incoming h u w coin actor i := by
  obtain ⟨paid,got⟩ := cash.net w coin away
  rw [paid,got]
  exact ⟨Nat.sub_le ..,Nat.sub_le ..⟩

theorem Cash.exact (cash : Cash d h u x s t b actor i)
    (w : Fin n) (coin : Asset) (away : w ≠ h.config.hub.vault) (separate : Distinct h) :
    debit s t w coin = cap d h w coin b ∧
    credit s t w coin = incoming h u w coin actor i := by
  obtain ⟨paid,got⟩ := cash.net w coin away
  rw [paid,got,cap,cash.decoded]
  rcases N3xTerms.unilateral separate u w coin actor i with zero | zero <;> simp [zero]

theorem Cash.loss (cash : Cash d h u x s t b actor i)
    (w : Fin n) (coin : Asset) (away : w ≠ h.config.hub.vault)
    (lost : t.balance coin w < s.balance coin w) :
    w = actor ∧ ((∃ x y z, i = .deposit x y z ∧ 0 < N3xLedger.totalAt h.config.hub coin x y z) ∨
      (∃ q, i = .burn q ∧ h.config.hub.token = coin ∧ 0 < q)) := by
  have pos := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt lost) (cash.bounds w coin away).1
  rw [cap,cash.decoded] at pos
  change 0 < outgoing h w coin actor i at pos
  have same : w = actor := by
    apply Decidable.byContradiction
    intro ne
    cases i <;> simp [outgoing,ne] at pos
  subst w
  refine ⟨rfl,?_⟩
  cases i with
  | deposit x y z => exact .inl ⟨x,y,z,rfl,by simpa [outgoing] using pos⟩
  | burn q =>
    by_cases token : h.config.hub.token = coin
    · exact .inr ⟨q,rfl,token,by simpa [outgoing,token] using pos⟩
    simp [outgoing,token] at pos
  | claimFees | tolerance => contradiction

end SoraSwap.N3xCash

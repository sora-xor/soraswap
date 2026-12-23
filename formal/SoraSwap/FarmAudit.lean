/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmAllowance
import SoraSwap.RequestBook
import SoraSwap.WriterAudit

/-!
On a farm the charge is exact for each consuming action. Derive the
total of all withdrawals from the wallet before offsetting any returns.
The credential and complete browser request distinguish allowances.
-/
namespace SoraSwap.FarmAudit
open FarmCalls (Snapshot)
open FarmPosted (Manager Ready step clean)
open FarmAllowance (limit)
open WalletBounds (spent received debit charges Loss)
open PostedHistory (Policy scan posted)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open Ledger (State Asset)
open BodyBook (label paid Body)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {start z : Snapshot n}
  {xs l r : List (Step p n)} {w : Fin n} {coin : Asset} {s : State n} {price : Body → Nat}
  {allow : EffectAudit.Permits n}

def Exact (s : State n) (w : Fin n) (coin : Asset) (xs : List (Step p n)) (price : Body → Nat) :=
  ∀ l x r, xs = l ++ .invoke x :: r → FarmAllowance.Loss (ledger s l) w coin x →
    ∃ b, label x = some b ∧ price b = debit (ledger s l) (paid (ledger s l) x) w coin

theorem counted (all : Exact s w coin xs price) :
    spent s w coin xs = ((charges s w (fun _ => coin) xs).map price).sum := by
  unfold spent
  induction xs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | observe e =>
      apply ih
      intro l x r split
      exact all (.observe e :: l) x r (by rw [split]; rfl)
    | invoke x =>
      have tail : Exact (paid s x) w coin rest price := by
        intro l y r split
        exact all (.invoke x :: l) y r (by rw [split]; rfl)
      simp only [WalletBounds.total,charges,ih tail]
      split
      · rename_i h
        obtain ⟨_,less⟩ := h
        obtain ⟨b,tag,amount⟩ := all [] x rest rfl less
        simp only [tag,Option.toList_some,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,amount]
        rfl
      rename_i no
      have zero : debit s (paid s x) w coin = 0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (fun less => no ⟨true,less⟩))
      rw [zero,Nat.zero_add]

theorem exact (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.venue.treasury) (coin : Asset) :
    Exact start.ledger w coin xs (limit d c w coin) := by
  intro l x r split loss
  obtain ⟨s,v,a,m,i,req,_,_,app,_,_,why,account,tag,same,input,_⟩ :=
    FarmDebit.charged initial ok timed codec split away loss
  refine ⟨(a.ticket.key,req.val.body),by simp [label,tag],?_⟩
  have address := app.address
  unfold AssetIntent.Ticket.fields at address
  rw [same] at address
  rcases why with ⟨coinEq,rfl,rfl⟩ | ⟨coinEq,rfl,_,_,rfl,_⟩ <;>
    simp [limit,address,account,input,coinEq,debit,paid]

theorem every (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : xs = l ++ r) (away : w ≠ c.venue.treasury) (coin : Asset) :
    let s := start.ledger
    let budget := RequestBook.limit (limit d c w coin) l
    spent s w coin l ≤ budget ∧
    s.balance coin w + received s w coin l ≤ (ledger s l).balance coin w + budget := by
  subst xs
  obtain ⟨_,_,first,_⟩ := (FarmPosted.verified initial ok).every l r rfl
  have pass := EffectAudit.accept_prefix audit
  have equality := counted (exact initial first (WriterAudit.timed (d := d) pass) codec away coin)
  have small := Nat.le_trans (Nat.le_of_eq equality)
    (RequestBook.bounded pass w (fun _ => coin) (limit d c w coin))
  have cash := WalletBounds.accounting start.ledger w coin l
  exact ⟨small,by omega⟩

end SoraSwap.FarmAudit

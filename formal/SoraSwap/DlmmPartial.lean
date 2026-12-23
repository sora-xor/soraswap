/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BudgetRemainder

/-!
A difference between the sum of charged caps and the wallet's actual
spending must come from an executed partial generic pool fill. Recover
the precise journal position, signed request and both asset movements.
-/
namespace SoraSwap.DlmmPartial
open Ledger (Asset)
open BodyBook (Body label paid)
open WalletBounds (charges spent Loss debit)
open MultiSigner (ledger Step Call)
open SignerTimeline (Population)
open LiquidityPosted (Manager State Ready step)
open PostedHistory (Policy batch posted scan Approved)
open DlmmBudget (cap)
open BudgetRemainder (unfilled)

variable {n : Nat} {p : Population} {s t : Ledger.State n} {w : Fin n} {side : Bool}
  {assets : Bool → Asset} {price : Body → Nat} {xs : List (Step p n)} {d : Policy n}
  {c : Manager n} {start z : State n}

theorem short (unspent : 0 < unfilled s w assets side xs price) :
    ∃ l x r b, xs = l ++ .invoke x :: r ∧ Loss (ledger s l) (paid (ledger s l) x) w assets ∧
      label x = some b ∧
      debit (ledger s l) (paid (ledger s l) x) w (assets side) < price b := by
  unfold unfilled at unspent
  have positive : spent s w (assets side) xs < ((charges s w assets xs).map price).sum := by omega
  clear unspent
  unfold spent at positive
  induction xs generalizing s with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons e rest ih =>
    cases e with
    | observe e =>
      obtain ⟨l,x,r,b,split,proof⟩ := ih positive
      exact ⟨.observe e :: l,x,r,b,by rw [split]; rfl,proof⟩
    | invoke x =>
      by_cases cheap : ∃ b, Loss s (paid s x) w assets ∧ label x = some b ∧
          debit s (paid s x) w (assets side) < price b
      · obtain ⟨b,proof⟩ := cheap
        exact ⟨[],x,rest,b,rfl,proof⟩
      have tail : spent (paid s x) w (assets side) rest <
          ((charges (paid s x) w assets rest).map price).sum := by
        unfold spent
        simp only [WalletBounds.total,charges] at positive
        split at positive
        · rename_i loss
          cases tag : label x with
          | none => simp only [tag,Option.toList_none,List.nil_append] at positive; omega
          | some b =>
            have bound := Nat.le_of_not_lt (fun lt => cheap ⟨b,loss,tag,lt⟩)
            simp only [tag,Option.toList_some,List.cons_append,List.nil_append,
              List.map_cons,List.sum_cons] at positive
            omega
        omega
      obtain ⟨l,y,r,b,split,proof⟩ := ih tail
      exact ⟨.invoke x :: l,y,r,b,by rw [split]; rfl,proof⟩

theorem partialFill {vault : Fin n} {i : DlmmTerms.Terms}
    (cash : DlmmCash.Cash assets vault s t w i)
    (cheap : debit s t w (assets side) < i.cap side) :
    ∃ amount minimum used got, i = .swap side amount minimum false ∧ 0 < used ∧ used < amount ∧
      0 < got ∧ minimum ≤ got ∧
      t.balance (assets side) w + used = s.balance (assets side) w ∧
      t.balance (assets (!side)) w = s.balance (assets (!side)) w + got := by
  have eq := cash.settled
  unfold debit at cheap
  cases i with
  | swap base amount minimum full =>
    obtain ⟨used,got,pos,_,all,other,le,loss,gain⟩ := eq
    have same : side = base := by
      apply Decidable.byContradiction
      intro different
      simp [DlmmTerms.Terms.cap,different] at cheap
    subst base
    simp only [DlmmTerms.Terms.cap,ite_true] at cheap
    have short : used < amount := by omega
    have no : full = false := by cases full <;> simp_all
    exact ⟨amount,minimum,used,got,by rw [no],pos,short,other,le,loss,gain⟩
  | payout => simp [DlmmTerms.Terms.cap] at cheap
  | deposit x y =>
    obtain ⟨a,b⟩ := eq
    cases side <;> simp [DlmmTerms.Terms.cap] at cheap <;> omega

private theorem only {i : WriterBody.Input} {amount minimum : Nat}
    (parsed : DlmmTerms.terms d.resolve c i = some (.swap side amount minimum false)) :
    i.signature.root = SwapIntent.Route.pool.name := by
  unfold DlmmTerms.terms at parsed
  cases h : SwapIntent.route i.signature.root with
  | none =>
    simp only [h] at parsed
    split at parsed
    · obtain ⟨u,_,body⟩ := Option.bind_eq_some_iff.mp parsed
      cases u <;> simp [Option.bind_eq_some_iff] at body
    contradiction
  | some route =>
    simp only [h] at parsed
    generalize (if route.via then c.pool.routerAddress else c.pool.poolAddress) = address at parsed
    split at parsed
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp read
      have partialOrder := (DlmmTerms.Terms.swap.inj (Option.some.inj eq)).2.2.2
      have hit := List.find?_some h
      have name : i.signature.root = route.name := (of_decide_eq_true hit).symm
      cases route <;> first | exact name | contradiction
    contradiction

theorem witness (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (away : w ≠ c.pool.market.vault)
    (positive : 0 < unfilled start.ledger w c.pool.market.asset side xs (cap d c w side)) :
    ∃ l x r a req amount minimum used got,
      let u := ledger start.ledger l
      let v := paid u x
      xs = l ++ .invoke x :: r ∧ Approved d (batch x) a ∧ x.inv.entry.name = SwapIntent.Route.pool.name ∧
      x.tag = some (a.ticket.key,req) ∧
      DlmmTerms.decode d c w (a.ticket.key,req.val.body) = some (.swap side amount minimum false) ∧
      0 < used ∧ used < amount ∧ 0 < got ∧ minimum ≤ got ∧
      v.balance (c.pool.market.asset side) w + used = u.balance (c.pool.market.asset side) w ∧
      v.balance (c.pool.market.asset (!side)) w = u.balance (c.pool.market.asset (!side)) w + got := by
  obtain ⟨l,x,r,b,split,⟨coin,loss⟩,tag,cheap⟩ := short positive
  have delta : DlmmWallet.Changed (ledger start.ledger l) x w (c.pool.market.asset coin) :=
    (Nat.ne_of_lt loss).symm
  obtain ⟨_,a,req,i,approved,who,actual,_,name,read,parsed,cash⟩ :=
    DlmmWallet.changed initial ok away split delta
  simp only [label,actual,Option.map_some,Option.some.injEq] at tag
  subst b
  simp only [cap,parsed,Option.map_some,Option.getD_some] at cheap
  obtain ⟨amount,minimum,used,got,rfl,proof⟩ := partialFill cash cheap
  refine ⟨l,x,r,a,req,amount,minimum,used,got,split,approved,?_,actual,parsed,proof⟩
  simp only [DlmmTerms.decode,who,ite_true,read,Option.bind_eq_bind,Option.bind_some] at parsed
  exact name.symm.trans (only (d := d) parsed)

end SoraSwap.DlmmPartial

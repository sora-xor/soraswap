/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverGas
import C10CoverPermit

/-! The postconditions of the compiled fund_reserve payment in the two-account
ledger. The caller is account 0 and the configured reserve is account 1.
Amounts are in units of 10⁻²⁸. Admission is a separate input. -/
namespace CoverPayment
open SoraSwap
open GuestCover (payment)
open GuestPrincipal (quantity)
open Ledger (Admit State Backed run)

structure Ensures (allow : Admit 2) (s t : State 2) : Prop where
  positive : 0 < quantity
  authorized : allow s payment.op = true
  registered : s.policy 7 ≠ .absent
  funds : quantity ≤ s.balance 7 0
  balances : ∀ (who : Fin 2) (coin : Ledger.Asset),
    t.balance coin who = s.balance coin who -
      (if who = 0 ∧ coin = 7 then quantity else 0) +
      (if who = 1 ∧ coin = 7 then quantity else 0)
  supply : ∀ coin, t.supply coin = s.supply coin
  policies : ∀ coin, t.policy coin = s.policy coin
  backed : Backed s → Backed t

variable {allow : Admit 2} {s t : State 2}

private theorem singleton (allow : Admit 2) (s : State 2) (o : Ledger.Op 2) :
    run allow s [o] = Ledger.step allow s o := by
  rw [run]
  cases Ledger.step allow s o <;> rfl

private theorem admissible (s : State 2) :
    Ledger.allowed s payment.op.asset payment.op.action = true ↔
      s.policy 7 ≠ .absent ∧ quantity ≤ s.balance 7 0 := by
  change decide (s.policy 7 ≠ .absent ∧ 0 < quantity ∧ quantity ≤ s.balance 7 0) = true ↔ _
  simp only [decide_eq_true_eq,show 0 < quantity by decide,true_and]

theorem failure :
    run allow s [payment.op] = none ↔
      allow s payment.op = false ∨ s.policy 7 = .absent ∨ s.balance 7 0 < quantity := by
  simp [singleton,Ledger.step,admissible]
  cases h : allow s payment.op <;> by_cases live : s.policy 7 = .absent <;> simp [live]

theorem admission (auth : allow s payment.op = true) (live : s.policy 7 ≠ .absent)
    (funds : quantity ≤ s.balance 7 0) :
    ∃ t, run allow s [payment.op] = some t := by
  rw [singleton,Ledger.step,auth,(admissible s).mpr ⟨live,funds⟩]
  exact ⟨_,rfl⟩

theorem ensures (ok : run allow s [payment.op] = some t) : Ensures allow s t := by
  have guard := mt failure.mpr (by rw [ok]; simp : run allow s [payment.op] ≠ none)
  have step := (singleton allow s payment.op).symm.trans ok
  obtain ⟨auth,delta,total⟩ := Ledger.exact_step step
  refine ⟨by decide,auth,fun h => guard (.inr (.inl h)),
    Nat.le_of_not_lt fun h => guard (.inr (.inr h)),?_,?_,?_,Ledger.preserves step⟩
  · intro who coin
    by_cases same : coin = 7
    · subst coin
      obtain ⟨limit,net⟩ := delta who
      change (if who = 0 then quantity else 0) ≤ s.balance 7 who at limit
      change t.balance 7 who + (if who = 0 then quantity else 0) =
        s.balance 7 who + (if who = 1 then quantity else 0) at net
      simp only [and_true]
      omega
    · simp [same,(Ledger.frame step coin same).2.2]
  · intro coin
    by_cases same : coin = 7
    · subst coin
      exact total
    · exact (Ledger.frame step coin same).2.1
  · intro coin
    by_cases same : coin = 7
    · subst coin
      exact Ledger.transfer_policy (a := 7) (x := 0) (y := 1) (qty := quantity) step
    · exact (Ledger.frame step coin same).1

private theorem extensional {u v : State 2}
    (policies : ∀ coin, u.policy coin = v.policy coin)
    (supply : ∀ coin, u.supply coin = v.supply coin)
    (balances : ∀ who coin, u.balance coin who = v.balance coin who) : u = v := by
  cases u
  cases v
  rw [State.mk.injEq]
  exact ⟨funext policies,funext supply,funext fun coin => funext fun who => balances who coin⟩

theorem exact : run allow s [payment.op] = some t ↔ Ensures allow s t := by
  refine ⟨ensures,fun post => ?_⟩
  obtain ⟨u,ok⟩ := admission post.authorized post.registered post.funds
  have h := ensures ok
  have eq : u = t := extensional
    (fun a => (h.policies a).trans (post.policies a).symm)
    (fun a => (h.supply a).trans (post.supply a).symm)
    (fun i a => (h.balances i a).trans (post.balances i a).symm)
  exact ok.trans (congrArg some eq)

-- Authorize exactly the one resolved operation, including its direction and amount.
def authorize : Admit 2 := fun _ op =>
  match op.action with
  | .transfer src dst q => decide (op.asset = 7 ∧ src = 0 ∧ dst = 1 ∧ q = quantity)
  | _ => false

theorem onlyPayment (s : State 2) (op : Ledger.Op 2) :
    authorize s op = true ↔ op = payment.op := by
  rcases op with ⟨a,action⟩
  cases action <;> simp [authorize,GuestCover.payment,GuestPrincipal.payment,quantity]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem otherOperation (s : State 2) {op : Ledger.Op 2} (different : op ≠ payment.op) :
    run authorize s [op] = none := by
  simp [singleton,Ledger.step,onlyPayment,different]

private def held (who : Fin 2) (amount : Nat) : State 2 :=
  ⟨fun a => if a = 7 then .closed else .absent,
   fun a => if a = 7 then amount else 0,
   fun a i => if i = who ∧ a = 7 then amount else 0⟩

def opening := held 0 quantity
def closing := held 1 quantity
def short := held 0 (quantity-1)

theorem balances :
    opening.balance 7 0 = 25*10^26 ∧ opening.balance 7 1 = 0 ∧
    closing.balance 7 0 = 0 ∧ closing.balance 7 1 = 25*10^26 ∧
    opening.supply 7 = quantity ∧ closing.supply 7 = quantity ∧
    ∀ coin, coin ≠ 7 → opening.supply coin = 0 ∧ closing.supply coin = 0 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro coin other
  simp [opening,closing,held,other]

theorem openingBacked : Backed opening := by
  intro coin
  rw [show List.finRange 2 = [0,1] by decide]
  by_cases h : coin = 7 <;> simp [opening,held,h]

theorem paid : run authorize opening [payment.op] = some closing := by
  obtain ⟨t,ok⟩ := admission (s := opening) (allow := authorize)
    ((onlyPayment _ _).mpr rfl) (by decide) (by decide)
  have h := ensures ok
  have eq : t = closing := by
    refine extensional h.policies h.supply ?_
    intro who coin
    rw [h.balances]
    by_cases zero : who = 0 <;> by_cases here : coin = 7 <;>
      simp [opening,closing,held,zero,here]
  exact ok.trans (congrArg some eq)

theorem closingBacked : Backed closing := (ensures paid).backed openingBacked

theorem shortfall : run authorize short [payment.op] = none :=
  failure.mpr (.inr (.inr (by decide)))

theorem refused : run (fun _ _ => false) opening [payment.op] = none :=
  failure.mpr (.inl rfl)

theorem settled :
    ∃ out, GuestCover.settle authorize opening = some out ∧ out.ledger = closing ∧
      out.charges = [180] ∧ CodeC10PriceReceipt.cost out.charges [] [] ≤ GuestCover.guest.ctx.gas :=
  GuestCover.settlement paid

theorem rejected :
    GuestCover.settle authorize short = none ∧
    GuestCover.settle (fun _ _ => false) opening = none :=
  ⟨GuestCover.refusal shortfall,GuestCover.refusal refused⟩

end CoverPayment

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xPublic

/-!
A claim can be checked at any position in a history. The owner is fixed
at the opening boundary. The amount leaves the vault in exactly the
recorded assets and equals the entire outstanding fee entitlement.
-/
namespace SoraSwap.N3xPublic
open Ledger (Asset)

variable {n : Nat} {s t u : View n} {actions left right : List (Action n)}
  {a : Action n} {owner recipient : Fin n} {q : Int}

def View.funded (s : View n) :=
  0 ≤ s.fees.usdt ∧ 0 ≤ s.fees.usdc ∧ 0 ≤ s.fees.kusd

theorem Step.funded (ok : Step s t a) (initial : s.funded) : t.funded := by
  unfold View.funded at *
  cases a with
  | mint user x amount =>
    change Deposit s t user x amount at ok
    have h := ok.growing
    omega
  | burn user amount result =>
    change Redeem s t user amount result at ok
    have h := ok.growing
    omega
  | claim owner recipient amount =>
    change Fees s t owner recipient amount at ok
    have h := ok.cleared
    omega

theorem History.funded (ok : History s actions t) (initial : s.funded) : t.funded := by
  induction ok with
  | nil => exact initial
  | cons step _ ih => exact ih (step.funded initial)

/-- Concatenation is permitted exactly at a shared boundary. -/
theorem History.append :
    History s (left ++ right) t ↔ ∃ u, History s left u ∧ History u right t := by
  induction left generalizing s with
  | nil =>
    simp only [List.nil_append]
    constructor
    · exact fun h => ⟨_,.nil,h⟩
    · rintro ⟨_,h,tail⟩
      cases h
      exact tail
  | cons a left ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases h with
      | cons head rest =>
        obtain ⟨u,prior,tail⟩ := ih.mp rest
        exact ⟨u,.cons head prior,tail⟩
    · rintro ⟨u,prior,tail⟩
      cases prior with
      | cons head rest => exact .cons head (ih.mpr ⟨_,rest,tail⟩)

/-- In every prefix the cumulative withdrawals are bounded by the
    opening reserves plus new fees. Equality pins down all three legs. -/
theorem History.ceiling (ok : History s (left ++ right) t) (initial : s.funded) :
    ∃ u, History s left u ∧ History u right t ∧ u.funded ∧
      (left.map Action.paid).sum ≤ s.reserved + (u.accrued - s.accrued) ∧
      ((left.map Action.paid).sum = s.reserved + (u.accrued - s.accrued) ↔
        u.fees = ⟨0,0,0⟩) := by
  obtain ⟨u,prior,tail⟩ := History.append.mp ok
  have pos := prior.funded initial
  have h := prior.report.fees
  refine ⟨u,prior,tail,pos,?_⟩
  unfold View.reserved at h
  unfold View.funded at pos
  rw [show u.fees = ⟨u.fees.usdt,u.fees.usdc,u.fees.kusd⟩ from rfl,Amounts.mk.injEq]
  unfold View.reserved
  omega

structure Withdrawal (opening s t : View n) (prior : List (Action n))
    (owner recipient : Fin n) (q : Int) : Prop where
  authorized : owner = opening.owner
  distinct : recipient ≠ opening.vault
  paid : 0 < q ∧ q = s.reserved
  cleared : t.fees = ⟨0,0,0⟩
  reconciled : (prior.map Action.paid).sum + q = opening.reserved + (s.accrued - opening.accrued)
  receipt : ∀ coin : Asset, 0 ≤ s.atCoin coin s.fees ∧
    t.balance coin recipient = s.balance coin recipient + s.atCoin coin s.fees ∧
    t.balance coin opening.vault = s.balance coin opening.vault - s.atCoin coin s.fees ∧
    ∀ other, other ≠ recipient → other ≠ opening.vault → t.balance coin other = s.balance coin other

theorem History.withdrawal (ok : History s (left ++ .claim owner recipient q :: right) t) :
    ∃ u v, History s left u ∧ Fees u v owner recipient q ∧ History v right t ∧
      Withdrawal s u v left owner recipient q := by
  obtain ⟨u,prior,tail⟩ := History.append.mp ok
  cases tail with
  | @cons _ v _ _ _ head rest =>
    change Fees u v owner recipient q at head
    obtain ⟨ownerEq,out,empty,paid,positive⟩ := claimed head
    have h := fees head
    have vault := prior.report.config.1.1.1.1.1
    have sep := h.distinct
    refine ⟨u,v,prior,head,rest,ownerEq.trans prior.report.config.1.1.1.1.2,?_,
      ⟨positive,paid⟩,empty,?_,?_⟩
    · rw [← vault]
      exact sep
    · have count := prior.report.fees
      change q = u.reserved at paid
      omega
    · intro coin
      rw [← vault]
      have none : visible u v recipient = 0 := by
        have alternatives := h.choice
        omega
      refine ⟨?_,?_,?_,fun _ other away => h.other _ away other⟩
      · have pos := head.nonnegative
        unfold View.atCoin
        split <;> split <;> split <;> omega
      · rw [h.balance,outflow head.config,out]
        simp [sep,none]
      · rw [h.balance,outflow head.config,out]
        simp [Ne.symm sep,Int.sub_eq_add_neg]

/-- From one claim to any later one, every unit withdrawn by either
    the later recipient or intervening recipients must have accrued
    strictly after the first payout. -/
theorem History.renewal {owner' recipient' : Fin n} {q' : Int}
    (ok : History s (.claim owner recipient q ::
      (left ++ .claim owner' recipient' q' :: right)) t) :
    ∃ u v w, Fees s u owner recipient q ∧ History u left v ∧
      Fees v w owner' recipient' q' ∧ History w right t ∧
      owner = owner' ∧ 0 < q' ∧
      (left.map Action.paid).sum + q' = v.accrued - u.accrued ∧
      (u.mintFees < v.mintFees ∨ u.redeemFees < v.redeemFees) := by
  cases ok with
  | @cons _ u _ _ _ first rest =>
    change Fees s u owner recipient q at first
    obtain ⟨v,w,between,last,tail,receipt⟩ := rest.withdrawal
    have earlier := (claimed first).1
    have later := receipt.authorized
    have zero : u.reserved = 0 := by simp [View.reserved, (claimed first).2.2.1]
    have after := receipt.reconciled
    have pos := receipt.paid.1
    have paid := between.report.fees.1
    refine ⟨u,v,w,first,between,last,tail,
      earlier.trans (first.config.1.1.1.1.2.symm.trans later.symm),pos,by omega,?_⟩
    unfold View.accrued at after
    omega

/-- A rise in either counter requires a corresponding call in the
    intervening history. A positive fee cannot be produced by a claim. -/
theorem History.source (ok : History s actions t) :
    (s.mintFees < t.mintFees → ∃ user x q, Action.mint user x q ∈ actions ∧ 0 < q) ∧
    (s.redeemFees < t.redeemFees →
      ∃ user q result, Action.burn user q result ∈ actions ∧ 0 < q ∧ 0 < result) := by
  induction ok with
  | nil => simp
  | @cons s u t a rest head _ ih =>
    constructor
    · intro rise
      by_cases h : u.mintFees < t.mintFees
      · obtain ⟨user,x,q,mem,pos⟩ := ih.1 h
        exact ⟨user,x,q,List.mem_cons_of_mem _ mem,pos⟩
      cases a with
      | mint user x q =>
        change Deposit s u user x q at head
        exact ⟨user,x,q,by simp,head.positive⟩
      | burn user q result =>
        change Redeem s u user q result at head
        have eq := head.accounting.1
        omega
      | claim owner recipient q =>
        change Fees s u owner recipient q at head
        have eq := head.accounting.1
        omega
    · intro rise
      by_cases h : u.redeemFees < t.redeemFees
      · obtain ⟨user,q,result,mem,pos⟩ := ih.2 h
        exact ⟨user,q,result,List.mem_cons_of_mem _ mem,pos⟩
      cases a with
      | mint user x q =>
        change Deposit s u user x q at head
        have eq := head.accounting.1
        omega
      | burn user q result =>
        change Redeem s u user q result at head
        exact ⟨user,q,result,by simp,head.positive,head.paid⟩
      | claim owner recipient q =>
        change Fees s u owner recipient q at head
        have eq := head.accounting.2
        omega

theorem History.between {owner' recipient' : Fin n} {q' : Int}
    (ok : History s (.claim owner recipient q ::
      (left ++ .claim owner' recipient' q' :: right)) t) :
    owner = owner' ∧
    ((∃ user x amount, Action.mint user x amount ∈ left ∧ 0 < amount) ∨
      (∃ user amount result, Action.burn user amount result ∈ left ∧
        0 < amount ∧ 0 < result)) := by
  obtain ⟨_,_,_,_,middle,_,_,same,_,_,rise⟩ := ok.renewal
  exact ⟨same,rise.imp middle.source.1 middle.source.2⟩

end SoraSwap.N3xPublic

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverInputs

/-! Successful local replies, including the exact fallback scale
and both dense-table continuations. Helpers are composed separately. -/
namespace SoraSwap.CodeCoverRules
open CodeCoverInputs
open CodeCoverQuestions (tree chain choose)
open CodeCoverSelect (select)
open CodeCoverDecode (decode decoded expected)
open CoverExecution (Config Controls State Ticket Terms active)
open CoverExecution.Projection (cash eligible lookup authorized)
open CodePolicy (Loaded)
open CoverScan (Table Dense Indexed)

variable {n : Nat} {image : Loaded} (h : CodeCoverImage.Checked image)
  {c : Config n} {k : Controls n} {s : State n} {g : Definition}
  {x : Ticket n} {a : Terms} {b : Table} {id : Nat}
private theorem nested {p q : Prop} [Decidable p] [Decidable q] (v : Option Bool) :
    (if p then if q then v else none else none) = if p ∧ q then v else none := by
  by_cases hp : p <;> simp [hp]

include h

theorem balance : decode image.file .balance constant = some false :=
  (decoded h .balance (f := constant) rfl).trans rfl

theorem ownerCheck (c : Config n) (actor : Fin n) :
    decode image.file .ownerCheck (owner c actor) = if c.owner = actor then some false else none := by
  rw [decoded h _ rfl]
  simp only [select,tree,choose,apply_ite expected]
  simp [owner,expected,eq_comm]

theorem existsCheck (s : State n) (id : Nat) :
    decode image.file .existsCheck (present s id) = if (lookup s id).isSome then some false else none := by
  rw [decoded h _ rfl]
  simp only [select,tree,choose,apply_ite expected]
  simp [present,expected]
  rfl

theorem move (src dst : Fin n) :
    decode image.file .move (self src dst) = if src ≠ dst then some false else none := by
  rw [decoded h _ rfl]
  simp only [select,tree,choose,apply_ite expected]
  simp [self,expected,eq_comm]

theorem fund (q : Nat) :
    decode image.file .fund (amount q) = if q > 0 then some false else none := by
  rw [decoded h _ rfl]
  simp only [select,tree,choose,apply_ite expected]
  simp [amount,expected]

theorem withdraw (c : Config n) (s : State n) (q : Nat) :
    decode image.file .withdraw (CodeCoverInputs.withdraw c s q) =
      if q > 0 ∧ cash c s ≥ s.reserved + q then some false else none := by
  rw [decoded h _ rfl]
  simp only [select,tree,CodeCoverQuestions.withdraw,chain,choose,apply_ite expected]
  simp [CodeCoverInputs.withdraw,amount,expected,nested]

abbrev saleGuard (c : Config n) (k : Controls n) (s : State n) (a : Terms) :=
  eligible c k a ∧ a.premium * 10000 ≥ a.payout * k.rate ∧ s.live < 64 ∧
  cash c s ≥ s.reserved ∧ cash c s + a.premium ≥ s.reserved + a.payout

set_option maxHeartbeats 1500000 in
theorem registration (acc : Accurate g c) (k : Controls n) (s : State n) (a : Terms) :
    decode image.file .register (sale g c k s a) =
      if saleGuard c k s a then some g.scale.isSome else none := by
  rw [decoded h _ rfl]
  cases e : g.scale.isSome <;>
    simp only [select,tree,CodeCoverQuestions.sale,CodeCoverQuestions.price,chain,choose,apply_ite expected]
  all_goals simp [sale,expected,nested,acc.found,acc.aligned,e,saleGuard,eligible,and_assoc]

theorem route (c : Config n) (s : State n) (actor : Fin n) (now : Nat) (x : Ticket n)
    (push : Bool) :
    decode image.file (if push then .push else .route) (claim c s actor now x) =
      if authorized c s actor now x push ∧ x.status = 2 then some false else none := by
  cases push <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [decoded h _ rfl]
    simp only [select,tree,CodeCoverQuestions.route,chain,choose,apply_ite expected]
    simp [claim,payout,expected,nested,authorized,and_left_comm,and_comm,eq_comm]
  · rw [decoded h _ rfl]
    simp only [select,tree,CodeCoverQuestions.push,chain,choose,apply_ite expected]
    simp [claim,payout,expected,nested,authorized,and_comm]

theorem pay (x : Ticket n) :
    decode image.file .pay (payout x) =
      if x.status = 2 ∧ x.paid = 0 ∧ 0 < x.terms.payout then some false else none := by
  rw [decoded h _ rfl]
  simp only [select,tree,CodeCoverQuestions.pay,chain,choose,apply_ite expected]
  simp [payout,expected,nested]

theorem close (dense : Dense b) (indexed : Indexed b s)
    (seen : lookup s id = some x) (ready : x.status = 2) :
    decode image.file .close (closure s b id x) =
      if x.terms.payout ≤ s.reserved then some (decide (b.index id ≠ b.count)) else none := by
  have live := (indexed.2 id).mpr ⟨x,seen,by simp [active,ready]⟩
  obtain ⟨⟨lo,hi⟩,matchId⟩ := dense.reverse id live
  rw [decoded h _ rfl]
  simp only [select,tree,CodeCoverQuestions.close,chain,choose,apply_ite expected]
  by_cases eq : b.index id = b.count
  · simp only [closure,lo,hi,matchId,decide_true,ite_true,expected]
    simp [eq]
  · simp [closure,expected,lo,hi,matchId,eq]

end SoraSwap.CodeCoverRules

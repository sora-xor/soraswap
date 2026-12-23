/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementOutput

/-!
Compare serializations of the same attempts, including their trusted
contexts, with a fixed ticket book and initial spent list. A different
attempt can win a race. The ticket it wins and the multiset of replies
are independent of the order. Consumption does not depend on the read.
-/
namespace SoraSwap.StatementOrder
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Attempt)
open StatementPermit (Grant authorize authorize_iff advance run)
open StatementOutput (Reply output)

variable {α : Type} {f : α → Claim} {book : List α} {used : List Word} {nonce : Word}
  {rs qs l tail : List Attempt} {r : Attempt} {a : α} {read : α → Reply}

def Eligible (f : α → Claim) (book : List α) (rs : List Attempt) (nonce : Word) :=
  ∃ q ∈ rs, q.request.nonce = nonce ∧ ∃ b, Grant f book [] q b

private theorem grant_iff :
    Grant f book used r a ↔ r.request.nonce ∉ used ∧ Grant f book [] r a :=
  ⟨fun ok => ⟨ok.fresh,by simp,ok.unique,ok.authorized⟩,
    fun ⟨fresh,ok⟩ => ⟨fresh,ok.unique,ok.authorized⟩⟩

private theorem step :
    nonce ∈ advance used r (authorize f book used r) ↔
    nonce ∈ used ∨ r.request.nonce = nonce ∧ ∃ b, Grant f book [] r b := by
  by_cases mem : nonce ∈ used
  · unfold advance
    split <;> simp [mem]
  by_cases same : r.request.nonce = nonce
  · subst nonce
    have ok : ∀ b, authorize f book used r = some b ↔ Grant f book [] r b := by
      intro b
      rw [authorize_iff,grant_iff,and_iff_right mem]
    unfold advance
    split <;> rename_i state <;> simp [Option.isSome_iff_exists,ok] at state <;> simp [state,mem]
  unfold advance
  split <;> simp [mem,same,Ne.symm same]

theorem spent : nonce ∈ (run f book used rs).used ↔ nonce ∈ used ∨ Eligible f book rs nonce := by
  induction rs generalizing used with
  | nil => simp [run,Eligible]
  | cons r rs ih =>
    simp only [run,ih,step,Eligible,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

theorem winner (split : rs = l ++ r :: tail) :
    (run f book used rs).grants[l.length]? = some (some a) ↔
    r.request.nonce ∉ used ∧ Grant f book [] r a ∧ ¬ Eligible f book l r.request.nonce := by
  rw [StatementPermit.granted split,grant_iff,spent,not_or]
  exact ⟨fun ⟨⟨fresh,first⟩,ok⟩ => ⟨fresh,ok,first⟩,fun ⟨fresh,ok,first⟩ => ⟨⟨fresh,first⟩,ok⟩⟩

theorem released {ys : List FundingPlan.Flow} (split : rs = l ++ r :: tail) :
    (output f read book used rs)[l.length]? = some (some ys) ↔
    ∃ a, (r.request.nonce ∉ used ∧ Grant f book [] r a ∧ ¬ Eligible f book l r.request.nonce) ∧
      read a = some ys := by
  simp only [StatementOutput.release_iff split,← winner split,StatementPermit.granted split]

theorem spent_perm (order : rs.Perm qs) :
    nonce ∈ (run f book used rs).used ↔ nonce ∈ (run f book used qs).used := by
  simp only [spent,Eligible,order.mem_iff]

/-- If two attempts are eligible for the same nonce, the unique ticket
    in the fixed book must be identical. -/
theorem sameTicket {q : Attempt} {b : α} (one : Grant f book [] r a)
    (two : Grant f book [] q b) (same : r.request.nonce = q.request.nonce) : a = b :=
  two.only one.member (one.authorized.nonce.trans same)

theorem ticket :
    some a ∈ (run f book used rs).grants ↔
    (f a).nonce ∉ used ∧ ∃ r ∈ rs, Grant f book [] r a := by
  induction rs generalizing used with
  | nil => simp [run]
  | cons r rs ih =>
    simp only [run,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    constructor
    · rintro (eq|⟨fresh,rest⟩)
      · obtain ⟨fresh,ok⟩ := grant_iff.mp (authorize_iff.mp eq.symm)
        exact ⟨ok.authorized.nonce.symm ▸ fresh,.inl ok⟩
      refine ⟨fun mem => fresh ?_,.inr rest⟩
      exact step.mpr (.inl mem)
    rintro ⟨fresh,ok|rest⟩
    · exact .inl (authorize_iff.mpr (grant_iff.mpr ⟨ok.authorized.nonce ▸ fresh,ok⟩)).symm
    cases choice : authorize f book used r with
    | none => exact .inr ⟨fresh,rest⟩
    | some b =>
      by_cases same : (f a).nonce = r.request.nonce
      · obtain ⟨q,_,eligible⟩ := rest
        have current := (grant_iff.mp (authorize_iff.mp choice)).2
        exact .inl (congrArg some (sameTicket eligible current
          (eligible.authorized.nonce.symm.trans same)))
      exact .inr ⟨by simp [advance,same,fresh],rest⟩

theorem distinct : ((run f book used rs).grants.filter Option.isSome).Nodup := by
  induction rs generalizing used with
  | nil => simp [run]
  | cons r rs ih =>
    rw [run]
    cases choice : authorize f book used r with
    | none => exact ih
    | some a =>
      simp only [List.filter_cons,Option.isSome_some,ite_true,List.nodup_cons]
      refine ⟨?_,ih⟩
      simp [ticket,advance,(authorize_iff.mp choice).authorized.nonce]

private theorem partition (xs : List (Option α)) :
    xs.Perm (xs.filter Option.isSome ++
      List.replicate (xs.length - (xs.filter Option.isSome).length) none) := by
  let rest := xs.filter fun x => !x.isSome
  have perm : ((xs.filter Option.isSome) ++ rest).Perm xs :=
    List.filter_append_perm Option.isSome _
  have size := perm.length_eq
  rw [List.length_append] at size
  have empty : rest = List.replicate rest.length none := by
    apply List.eq_replicate_of_mem
    intro x mem
    exact Option.not_isSome_iff_eq_none.mp (by simpa using (List.mem_filter.mp mem).2)
  rw [show xs.length - (xs.filter Option.isSome).length = rest.length by omega,← empty]
  exact perm.symm

/-- Preserve all winning tickets, including those whose audit withholds
    a statement, and the multiplicity of denials. -/
theorem grants_perm (order : rs.Perm qs) :
    (run f book used rs).grants.Perm (run f book used qs).grants := by
  have wins : ((run f book used rs).grants.filter Option.isSome).Perm
      ((run f book used qs).grants.filter Option.isSome) := by
    apply (List.perm_ext_iff_of_nodup distinct distinct).mpr
    intro x
    cases x <;> simp [ticket,order.mem_iff]
  refine (partition _).trans (List.Perm.trans ?_ (partition _).symm)
  rw [StatementPermit.length,StatementPermit.length,order.length_eq,wins.length_eq]
  exact wins.append (.refl _)

theorem replies_perm (order : rs.Perm qs) :
    (output f read book used rs).Perm (output f read book used qs) := by
  unfold output
  exact (grants_perm order).map _

end SoraSwap.StatementOrder

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementOrder
import SoraSwap.StatementRecovery

/-!
Characterize the observed answers and durable flags under retries.
Order invariance of the *multiset of replies* requires delivery.
The durable set is independent of delivery and audit success.
-/
namespace SoraSwap.StatementSchedule
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Attempt)
open StatementCommit (restore)
open StatementPermit (Grant run authorize_iff)
open StatementOutput (Reply output publicSpent sameGate)
open StatementOrder (Eligible)
open StatementRecovery (Job serve step attempts simulate durable)

variable {α β : Type} {f : α → Claim} {g : β → Claim} {read : α → Reply} {view : β → Reply}
  {book : List α} {other : List β} {used : List Word} {w : Word}
  {jobs l tail more : List Job} {j : Job} {rs qs : List Attempt}

theorem spent :
    (serve f read book (restore used) jobs).1 w = true ↔
      w ∈ used ∨ Eligible f book (attempts jobs) w := by
  rw [durable,restore,decide_eq_true_eq,StatementOrder.spent]

theorem order {otherRead : α → Reply} (same : (attempts jobs).Perm (attempts more)) :
    (serve f read book (restore used) jobs).1 = (serve f otherRead book (restore used) more).1 := by
  funext nonce
  apply Bool.eq_iff_iff.mpr
  rw [durable,durable,restore,restore,decide_eq_true_eq,decide_eq_true_eq]
  exact StatementOrder.spent_perm same

theorem winner {ys : List FundingPlan.Flow} (split : jobs = l ++ j :: tail) :
    (serve f read book (restore used) jobs).2[l.length]? = some (some ys) ↔
      j.phase = .finish ∧ j.attempt.request.nonce ∉ used ∧
      ¬ Eligible f book (attempts l) j.attempt.request.nonce ∧
      ∃ a, Grant f book [] j.attempt a ∧ read a = some ys := by
  rw [simulate split]
  split
  · rename_i finished
    rw [StatementOrder.released rfl,and_iff_right finished]
    constructor
    · rintro ⟨a,⟨fresh,ok,first⟩,eq⟩
      exact ⟨fresh,first,a,ok,eq⟩
    rintro ⟨fresh,first,a,ok,eq⟩
    exact ⟨a,⟨fresh,ok,first⟩,eq⟩
  · simp_all

def finish (r : Attempt) : Job := ⟨r,.finish⟩

theorem serial (f : α → Claim) (read : α → Reply) (book : List α)
    (used : List Word) (rs : List Attempt) :
    serve f read book (restore used) (rs.map finish) =
      (restore (run f book used rs).used,output f read book used rs) := by
  induction rs generalizing used with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,serve,step,finish,StatementCommit.exact,ih,run,output]

theorem delivered (same : rs.Perm qs) :
    (serve f read book (restore used) (rs.map finish)).2.Perm
      (serve f read book (restore used) (qs.map finish)).2 := by
  rw [serial,serial]
  exact StatementOrder.replies_perm same

def Agreement (f : α → Claim) (g : β → Claim) (read : α → Reply) (view : β → Reply)
    (book : List α) (other : List β) (used : List Word) (jobs : List Job) :=
  ∀ l j tail, jobs = l ++ j :: tail → j.phase = .finish → ∀ a b,
    Grant f book (run f book used (attempts l)).used j.attempt a →
    Grant g other (run g other used (attempts l)).used j.attempt b → read a = view b

/-- Same public claims imply the same spent flags. A difference in
    private reads is visible exactly at a finished winning request. -/
theorem observable (same : book.map f = other.map g) :
    serve f read book (restore used) jobs = serve g view other (restore used) jobs ↔
      Agreement f g read view book other used jobs := by
  constructor
  · intro eq l j tail split done a b one two
    have hit := congrArg (fun p => p.2[l.length]?) eq
    rw [simulate split,simulate split,ite_eq_left done,ite_eq_left done,StatementOutput.position rfl,
      StatementOutput.position rfl,authorize_iff.mpr one,authorize_iff.mpr two] at hit
    exact Option.some.inj hit
  intro agree
  apply Prod.ext
  · rw [durable,durable,publicSpent same]
  apply List.ext_getElem?
  intro i
  by_cases inside : i < jobs.length
  · let before := jobs.take i
    have cut : jobs = before ++ jobs[i] :: jobs.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons inside]
      exact (List.take_append_drop i jobs).symm
    have len : before.length = i := by simp [before,Nat.min_eq_left (Nat.le_of_lt inside)]
    have eq : (serve f read book (restore used) jobs).2[before.length]? =
        (serve g view other (restore used) jobs).2[before.length]? := by
      rw [simulate cut,simulate cut]
      split
      · rename_i done
        rw [StatementOutput.position rfl,StatementOutput.position rfl,publicSpent same]
        have hit := sameGate same (run g other used (attempts before)).used jobs[i].attempt
        cases one : StatementPermit.authorize f book (run g other used (attempts before)).used
          jobs[i].attempt <;>
          cases two : StatementPermit.authorize g other (run g other used (attempts before)).used
            jobs[i].attempt <;> rw [one,two] at hit
        · rfl
        · contradiction
        · contradiction
        rw [← publicSpent same] at one
        exact congrArg some (agree _ _ _ cut done _ _ (authorize_iff.mp one) (authorize_iff.mp two))
      · rfl
    rw [len] at eq
    exact eq
  rw [List.getElem?_eq_none (by rw [StatementRecovery.length]; omega),
    List.getElem?_eq_none (by rw [StatementRecovery.length]; omega)]

end SoraSwap.StatementSchedule

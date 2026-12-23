/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementPermit
import SoraSwap.WalletRows

/-!
Compare reader observations without exposing the private book or the
grant log. The output for a refusal and a failed audit is the same.
A successful audit of an idle wallet has a visible empty statement.
-/
namespace SoraSwap.StatementOutput
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Attempt Authorized)
open StatementPermit (Grant matching authorize advance run)
open FundingPlan (Flow)

abbrev Reply := Option (List Flow)

variable {α β : Type} {f : α → Claim} {g : β → Claim} {book : List α} {other : List β}
  {used : List Word} {r : Attempt} {rs l tail : List Attempt} {ys : List Flow}
  {read : α → Reply} {view : β → Reply}

def output (f : α → Claim) (read : α → Reply) (book : List α) (used : List Word)
    (rs : List Attempt) := (run f book used rs).grants.map fun answer => answer.bind read

theorem length (f : α → Claim) (read : α → Reply) (book : List α) (used : List Word)
    (rs : List Attempt) : (output f read book used rs).length = rs.length := by
  rw [output,List.length_map,StatementPermit.length]

theorem position (split : rs = l ++ r :: tail) :
    (output f read book used rs)[l.length]? =
      some ((authorize f book (run f book used l).used r).bind read) := by
  rw [output,List.getElem?_map,StatementPermit.atAttempt split]; rfl

theorem release_iff (split : rs = l ++ r :: tail) :
    (output f read book used rs)[l.length]? = some (some ys) ↔
    ∃ a, Grant f book (run f book used l).used r a ∧ read a = some ys := by
  rw [position split,Option.some.injEq,Option.bind_eq_some_iff]
  simp only [StatementPermit.authorize_iff]

theorem rejected (split : rs = l ++ r :: tail)
    (refuse : ∀ a ∈ book, ¬ Authorized (f a) r) :
    (output f read book used rs)[l.length]? = some none := by
  rw [position split]
  cases h : authorize f book (run f book used l).used r with
  | none => rfl
  | some a =>
    have ok := StatementPermit.authorize_iff.mp h
    exact (refuse a ok.member ok.authorized).elim

theorem once {before after : List Attempt} {q : Attempt}
    (accepted : (output f read book used (l ++ r :: before ++ q :: after))[l.length]? =
      some (some ys)) (same : q.request.nonce = r.request.nonce) :
    (output f read book used (l ++ r :: before ++ q :: after))[(l ++ r :: before).length]? =
      some none := by
  rw [output,List.getElem?_map,Option.map_eq_some_iff] at accepted
  obtain ⟨answer,granted,yes⟩ := accepted
  cases answer with
  | none => contradiction
  | some a => rw [output,List.getElem?_map,StatementPermit.once granted same]; rfl

/-- Authorization and the nonce update can be calculated without the
    private audit data or its outcome. -/
theorem publicGate (f : α → Claim) (book : List α) (used : List Word) (r : Attempt) :
    (authorize f book used r).map f = authorize id (book.map f) used r := by
  have eq : matching id (book.map f) r.request.nonce =
      (matching f book r.request.nonce).map f := by
    simp [matching,List.filter_map,Function.comp_def]
  unfold authorize
  rw [eq]
  split
  · rfl
  cases matching f book r.request.nonce with
  | nil => rfl
  | cons a more =>
    cases more with
    | nil => simp [apply_ite (Option.map f)]
    | cons => rfl

theorem sameGate (same : book.map f = other.map g) (used : List Word) (r : Attempt) :
    (authorize f book used r).map f = (authorize g other used r).map g := by
  rw [publicGate,publicGate,same]

theorem publicSpent (same : book.map f = other.map g) (used : List Word) (rs : List Attempt) :
    (run f book used rs).used = (run g other used rs).used := by
  induction rs generalizing used with
  | nil => rfl
  | cons r rs ih =>
    have eq := congrArg Option.isSome (sameGate same used r)
    simp only [Option.isSome_map] at eq
    simp only [run,advance,eq,ih]

def Agreement (f : α → Claim) (g : β → Claim) (read : α → Reply) (view : β → Reply)
    (book : List α) (other : List β) (used : List Word) (rs : List Attempt) :=
  ∀ l r tail, rs = l ++ r :: tail → ∀ a b,
    Grant f book (run f book used l).used r a →
    Grant g other (run g other used l).used r b → read a = view b

theorem observable (same : book.map f = other.map g) :
    output f read book used rs = output g view other used rs ↔
    Agreement f g read view book other used rs := by
  constructor
  · intro eq l r tail split a b one two
    have hit := congrArg (fun xs => xs[l.length]?) eq
    rw [position split,position split,StatementPermit.authorize_iff.mpr one,
      StatementPermit.authorize_iff.mpr two] at hit
    exact Option.some.inj hit
  intro agree
  apply List.ext_getElem?
  intro i
  by_cases lt : i < rs.length
  · let l := rs.take i
    let tail := rs.drop (i + 1)
    have split : rs = l ++ rs[i] :: tail := by
      have parts := List.take_append_drop i rs
      rw [List.drop_eq_getElem_cons lt] at parts
      exact parts.symm
    have len : l.length = i := by simp [l,Nat.min_eq_left (Nat.le_of_lt lt)]
    have hit := sameGate same (run f book used l).used rs[i]
    rw [publicSpent same] at hit
    have eq : (output f read book used rs)[l.length]? =
        (output g view other used rs)[l.length]? := by
      rw [position split,position split,publicSpent same]
      cases left : authorize f book (run g other used l).used rs[i] <;>
        cases right : authorize g other (run g other used l).used rs[i] <;>
        rw [left,right] at hit
      · rfl
      · contradiction
      · contradiction
      rw [← publicSpent same] at left
      exact congrArg some (agree _ _ _ split _ _ (StatementPermit.authorize_iff.mp left)
        (StatementPermit.authorize_iff.mp right))
    rw [len] at eq
    exact eq
  rw [List.getElem?_eq_none (by rw [length]; omega),List.getElem?_eq_none (by rw [length]; omega)]

theorem append (f : α → Claim) (read : α → Reply) (book : List α)
    (used : List Word) (l tail : List Attempt) :
    output f read book used (l ++ tail) =
      output f read book used l ++ output f read book (run f book used l).used tail := by
  simp only [output,StatementPermit.append,List.map_append]

end SoraSwap.StatementOutput

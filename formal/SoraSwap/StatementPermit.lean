/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementAuthority

/-!
A book contains server-issued challenges attached to private audit jobs.
Spend the nonce upon authorization, independently of any later audit or
disclosure. Reject an ambiguous nonce even for identical copies of a job.
The spent list must survive a restart and be serialized across readers.
-/
namespace SoraSwap.StatementPermit
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Attempt Authorized accepts accepts_iff)

variable {α β : Type}

def matching (describe : α → Claim) (book : List α) (nonce : Word) :=
  book.filter fun a => decide ((describe a).nonce = nonce)

def authorize (describe : α → Claim) (book : List α) (used : List Word) (r : Attempt) : Option α :=
  if r.request.nonce ∈ used then none
  else match matching describe book r.request.nonce with
  | [a] => if accepts (describe a) r then some a else none
  | _ => none

structure Grant (describe : α → Claim) (book : List α) (used : List Word)
    (r : Attempt) (a : α) : Prop where
  fresh : r.request.nonce ∉ used
  unique : matching describe book r.request.nonce = [a]
  authorized : Authorized (describe a) r

variable {f : α → Claim} {book : List α} {used : List Word} {r : Attempt} {a : α}
  {rs l tail : List Attempt} {nonce : Word}

theorem authorize_iff :
    authorize f book used r = some a ↔ Grant f book used r a := by
  constructor
  · unfold authorize
    split
    · intro bad; contradiction
    rename_i fresh
    split
    · rename_i candidate one
      split
      · rename_i ok
        intro eq
        cases eq
        exact ⟨fresh,one,accepts_iff.mp ok⟩
      · intro bad; contradiction
    · intro bad; contradiction
  intro grant
  simp [authorize,grant.fresh,grant.unique,accepts_iff.mpr grant.authorized]

theorem Grant.member (ok : Grant f book used r a) : a ∈ book := by
  have mem : a ∈ matching f book r.request.nonce := by rw [ok.unique]; exact List.mem_cons_self
  exact (List.mem_filter.mp mem).1

theorem Grant.only (ok : Grant f book used r a) {other : α} (mem : other ∈ book)
    (same : (f other).nonce = r.request.nonce) : other = a := by
  have present : other ∈ matching f book r.request.nonce :=
    List.mem_filter.mpr ⟨mem,decide_eq_true same⟩
  rw [ok.unique,List.mem_singleton] at present
  exact present

theorem blocked (spent : r.request.nonce ∈ used) : authorize f book used r = none := by
  simp [authorize,spent]

structure Run (α : Type) where
  used : List Word
  grants : List (Option α)

def advance (used : List Word) (r : Attempt) (answer : Option α) :=
  if answer.isSome then r.request.nonce :: used else used

def run (describe : α → Claim) (book : List α) (used : List Word) : List Attempt → Run α
  | [] => ⟨used,[]⟩
  | r :: rs =>
    let answer := authorize describe book used r
    let rest := run describe book (advance used r answer) rs
    ⟨rest.used,answer :: rest.grants⟩

theorem length (f : α → Claim) (book : List α) (used : List Word) (rs : List Attempt) :
    (run f book used rs).grants.length = rs.length := by
  induction rs generalizing used <;> simp_all [run]

theorem append (f : α → Claim) (book : List α) (used : List Word) (l tail : List Attempt) :
    run f book used (l ++ tail) =
      let first := run f book used l
      let next := run f book first.used tail
      ⟨next.used,first.grants ++ next.grants⟩ := by
  induction l generalizing used with
  | nil => simp [run]
  | cons h more ih => simp only [List.cons_append,run,ih]

theorem retained (mem : nonce ∈ used) : nonce ∈ (run f book used rs).used := by
  induction rs generalizing used with
  | nil => exact mem
  | cons h more ih =>
    rw [run]
    apply ih
    unfold advance
    split
    · exact List.mem_cons_of_mem _ mem
    · exact mem

theorem distinct (nd : used.Nodup) : (run f book used rs).used.Nodup := by
  induction rs generalizing used with
  | nil => exact nd
  | cons h more ih =>
    rw [run]
    apply ih
    cases choice : authorize f book used h with
    | none => exact nd
    | some item => exact List.nodup_cons.mpr ⟨(authorize_iff.mp choice).fresh,nd⟩

theorem atAttempt (split : rs = l ++ r :: tail) :
    (run f book used rs).grants[l.length]? =
      some (authorize f book (run f book used l).used r) := by
  rw [split,append]
  simp only [run,List.getElem?_append_right (Nat.le_of_eq (length f book used l)),
    length,Nat.sub_self,List.getElem?_cons_zero]

theorem granted (split : rs = l ++ r :: tail) :
    (run f book used rs).grants[l.length]? = some (some a) ↔
      Grant f book (run f book used l).used r a := by
  rw [atAttempt split,Option.some.injEq,authorize_iff]

theorem consumed (split : rs = l ++ r :: tail)
    (ok : (run f book used rs).grants[l.length]? = some (some a)) :
    r.request.nonce ∈ (run f book used rs).used := by
  rw [atAttempt split,Option.some.injEq] at ok
  rw [split,append]
  simp only [run,ok]
  exact retained List.mem_cons_self

/-- A later attempt may carry any signature and even use a different
    book. Once consumed, a nonce cannot be reintroduced by reissuing it. -/
theorem replay {g : β → Claim} {other : List β} {before after : List Attempt} {q : Attempt}
    (split : rs = l ++ r :: tail)
    (ok : (run f book used rs).grants[l.length]? = some (some a))
    (same : q.request.nonce = r.request.nonce) :
    (run g other (run f book used rs).used (before ++ q :: after)).grants[before.length]? =
      some none := by
  rw [atAttempt rfl,blocked (retained (same.symm ▸ consumed split ok))]

theorem once {before after : List Attempt} {q : Attempt}
    (accepted : (run f book used (l ++ r :: before ++ q :: after)).grants[l.length]? =
      some (some a)) (same : q.request.nonce = r.request.nonce) :
    (run f book used (l ++ r :: before ++ q :: after)).grants[(l ++ r :: before).length]? =
      some none := by
  rw [atAttempt rfl]
  have first : (run f book used (l ++ r :: before)).grants[l.length]? = some (some a) := by
    rw [List.append_assoc,List.cons_append,atAttempt (l := l) rfl] at accepted
    rw [atAttempt rfl]
    exact accepted
  rw [blocked (same.symm ▸ consumed rfl first)]

end SoraSwap.StatementPermit

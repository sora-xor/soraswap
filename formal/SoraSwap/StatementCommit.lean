/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementOutput

/-!
Prepare a signature check against a fixed challenge book without
reading any nonce state. Check the live server context and claim the
nonce in one atomic step. Only the winning worker gets a grant.
-/
namespace SoraSwap.StatementCommit
open StateRoot (Word)
open StatementMessage (Claim encode)
open StatementAuthority (Request Attempt matchesContext key)
open StatementPermit (matching authorize advance)

abbrev Store := Word → Bool

def restore (used : List Word) : Store := fun w => decide (w ∈ used)

def insert (s : Store) (nonce : Word) : Store := fun w => decide (w = nonce) || s w

variable {α β : Type}

def prepare (f : α → Claim) (book : List α) (req : Request) : Option α :=
  match matching f book req.nonce with
  | [a] =>
    let c := f a
    if key c.publicKey && EdDelivery.verify c.publicKey (encode c) req.signature then some a
    else none
  | _ => none

def commit (f : α → Claim) (book : List α) (s : Store) (r : Attempt) : Store × Option α :=
  if s r.request.nonce then (s,none) else
  match prepare f book r.request with
  | none => (s,none)
  | some a =>
    if matchesContext (f a) r then (insert s r.request.nonce,some a) else (s,none)

variable {f : α → Claim} {g : β → Claim} {book : List α} {other : List β}
  {s : Store} {w : Word} {r q : Attempt} {a : α} {used : List Word}

theorem restored (used : List Word) (nonce : Word) :
    restore (nonce :: used) = insert (restore used) nonce := by
  funext w
  simp [restore,insert]

theorem exact (f : α → Claim) (book : List α) (used : List Word) (r : Attempt) :
    commit f book (restore used) r =
      let answer := authorize f book used r
      (restore (advance used r answer),answer) := by
  by_cases spent : r.request.nonce ∈ used
  · simp [commit,restore,spent,StatementPermit.blocked spent,advance]
  simp only [commit,show restore used r.request.nonce = false by simp [restore,spent],
    Bool.false_eq_true,ite_false,prepare,authorize,spent]
  cases matching f book r.request.nonce with
  | nil => rfl
  | cons a more =>
    cases more with
    | cons => rfl
    | nil =>
      cases ctx : matchesContext (f a) r <;>
        cases pk : key (f a).publicKey <;>
        cases sig : EdDelivery.verify (f a).publicKey (encode (f a)) r.request.signature <;>
        simp [StatementAuthority.accepts,ctx,pk,sig,advance,restored]

theorem installed (win : (commit f book s r).2 = some a) :
    s r.request.nonce = false ∧ (commit f book s r).1 = insert s r.request.nonce ∧
    prepare f book r.request = some a ∧ matchesContext (f a) r = true := by
  cases h : s r.request.nonce with
  | true => simp [commit,h] at win
  | false =>
    cases answer : prepare f book r.request with
    | none => simp [commit,h,answer] at win
    | some b =>
      cases ctx : matchesContext (f b) r with
      | false => simp [commit,h,answer,ctx] at win
      | true =>
        simp [commit,h,answer,ctx] at win
        subst b
        simp [commit,h,answer,ctx]

theorem unchanged (lost : (commit f book s r).2 = none) : (commit f book s r).1 = s := by
  unfold commit at lost
  split at lost
  · rename_i h; simp [commit,h]
  rename_i h
  cases answer : prepare f book r.request with
  | none => simp [commit,h,answer]
  | some b =>
    cases ctx : matchesContext (f b) r with
    | false => simp [commit,h,answer,ctx]
    | true => simp [answer,ctx] at lost

theorem blocked (spent : s r.request.nonce = true) : commit f book s r = (s,none) := by
  simp [commit,spent]

theorem retained (spent : s w = true) : (commit f book s r).1 w = true := by
  cases result : (commit f book s r).2 with
  | none => rw [unchanged result,spent]
  | some a => rw [(installed result).2.1]; simp [insert,spent]

/-- A second worker can finish preparing before the winner reserves the
    nonce. Its context, signature, key and challenge book can all differ. -/
theorem excludes (win : (commit f book s r).2 = some a)
    (same : q.request.nonce = r.request.nonce) :
    commit g other (commit f book s r).1 q = ((commit f book s r).1,none) := by
  apply blocked
  rw [same,(installed win).2.1]
  simp [insert]

end SoraSwap.StatementCommit

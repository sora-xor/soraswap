/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementOutput

/-!
A reader chooses a nonce and signature from earlier replies, or stops.
The same trusted server supplies audience, channel and time to both runs.
The observation here is the sequence of attempts and replies. Timing,
server internals and transport behavior are outside this projection.
-/
namespace SoraSwap.StatementAdaptive
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Request Context Attempt Authorized)
open StatementPermit (Grant authorize run)
open StatementOutput (Reply output Agreement)

abbrev Client := List Reply → Option Request
abbrev Server := List Attempt → Request → Context

structure Transcript where
  attempts : List Attempt
  replies : List Reply

private abbrev Answers := List Attempt → List Reply

private def next (client : Client) (server : Server) (past : List Attempt) (seen : List Reply) :=
  ((client seen).map fun req => Attempt.mk (server past req) req).toList

private def ask (answer : Answers) (client : Client) (server : Server) : Nat → List Attempt
  | 0 => []
  | n+1 =>
    let past := ask answer client server n
    past ++ next client server past (answer past)

private def trace (answer : Answers) (client : Client) (server : Server) (fuel : Nat) : Transcript :=
  let rs := ask answer client server fuel
  ⟨rs,answer rs⟩

variable {α β : Type} {f : α → Claim} {g : β → Claim} {read : α → Reply} {view : β → Reply}
  {book : List α} {other : List β} {used : List Word} {client : Client} {server : Server}
  {fuel : Nat}

def play (f : α → Claim) (read : α → Reply) (book : List α) (used : List Word)
    (client : Client) (server : Server) (fuel : Nat) :=
  trace (output f read book used) client server fuel

theorem realized :
    (play f read book used client server fuel).replies =
      output f read book used (play f read book used client server fuel).attempts :=
  rfl

theorem bounded :
    let t := play f read book used client server fuel
    t.replies.length = t.attempts.length ∧ t.attempts.length ≤ fuel := by
  refine ⟨StatementOutput.length ..,?_⟩
  change (ask (output f read book used) client server fuel).length ≤ fuel
  induction fuel with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [ask,List.length_append,next]
    cases client _ <;> simp <;> omega

private theorem follow {one two : Answers}
    (agree : ∀ l tail, ask one client server fuel = l ++ tail → one l = two l) :
    trace one client server fuel = trace two client server fuel := by
  have same : ask one client server fuel = ask two client server fuel := by
    induction fuel with
    | zero => rfl
    | succ n ih =>
      let past := ask one client server n
      let more := next client server past (one past)
      have before : ∀ l tail, past = l ++ tail → one l = two l := by
        intro l tail cut
        apply agree l (tail ++ more)
        rw [← List.append_assoc,← cut]
        rfl
      have seen := before past [] (List.append_nil _).symm
      change past ++ more = _
      rw [ask]
      dsimp only [more,past] at seen ⊢
      rw [seen,ih before]
  unfold trace
  dsimp only
  rw [agree _ [] (List.append_nil _).symm,same]

/-- Exact comparison on the attempts actually made in the first run.
    Matching replies force the client to choose the same requests. -/
theorem observable (same : book.map f = other.map g) :
    play f read book used client server fuel = play g view other used client server fuel ↔
      Agreement f g read view book other used (play f read book used client server fuel).attempts := by
  rw [← StatementOutput.observable same]
  constructor
  · intro eq
    rw [← realized,eq,realized]
  intro eq
  apply follow
  intro l tail cut
  change (play f read book used client server fuel).attempts = l ++ tail at cut
  rw [cut,StatementOutput.append,StatementOutput.append] at eq
  exact (List.append_inj eq (by rw [StatementOutput.length,StatementOutput.length])).1

theorem privacy (same : book.map f = other.map g)
    (agree : ∀ l r tail, (play f read book used client server fuel).attempts = l ++ r :: tail →
      ∀ a b, f a = g b → Grant f book (run f book used l).used r a →
        Grant g other (run g other used l).used r b → read a = view b) :
    play f read book used client server fuel = play g view other used client server fuel := by
  apply (observable same).mpr
  intro l r tail cut a b first second
  have eq := StatementOutput.sameGate same (run f book used l).used r
  rw [StatementPermit.authorize_iff.mpr first,StatementOutput.publicSpent same,
    StatementPermit.authorize_iff.mpr second] at eq
  exact agree l r tail cut a b (Option.some.inj eq) first second

def silent (client : Client) (server : Server) (fuel : Nat) :=
  trace (fun rs => List.replicate rs.length none) client server fuel

theorem silent_replies :
    (silent client server fuel).replies =
      List.replicate (silent client server fuel).attempts.length none :=
  rfl

private theorem denied {rs : List Attempt} (refuse : ∀ r ∈ rs, ∀ a ∈ book, ¬ Authorized (f a) r) :
    output f read book used rs = List.replicate rs.length none ∧
      (run f book used rs).used = used := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have off : authorize f book used r = none := by
      cases h : authorize f book used r with
      | none => rfl
      | some a =>
        have ok := StatementPermit.authorize_iff.mp h
        exact (refuse r List.mem_cons_self a ok.member ok.authorized).elim
    have rest := ih fun q mem => refuse q (List.mem_cons_of_mem r mem)
    simp only [output,run,off,StatementPermit.advance,Option.isSome_none,Bool.false_eq_true,
      ite_false,List.map_cons,Option.bind_none,List.length_cons,List.replicate_succ] at rest ⊢
    exact ⟨congrArg (List.cons none) rest.1,rest.2⟩

/-- Without any authorized attempt along the all-withheld path, the
    transcript is independent even of the claim book and spent list. -/
theorem withheld
    (refuse : ∀ r ∈ (silent client server fuel).attempts, ∀ a ∈ book, ¬ Authorized (f a) r) :
    play f read book used client server fuel = silent client server fuel ∧
      (run f book used (play f read book used client server fuel).attempts).used = used := by
  have same : play f read book used client server fuel = silent client server fuel := by
    symm
    apply follow
    intro l tail cut
    apply Eq.symm
    apply (denied ?_).1
    intro r mem
    exact refuse r (by change _ ∈ ask _ _ _ _; rw [cut]; exact List.mem_append_left _ mem)
  rw [same]
  exact ⟨rfl,(denied (read := read) refuse).2⟩

end SoraSwap.StatementAdaptive

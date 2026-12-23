/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReverseStep

/-! Walk literal runs and escapes from right to left. The recurrence
includes both sides of each backslash, including skipped boundaries. -/
namespace SoraSwap.ReverseSweep
open Privacy (Bytes)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open SeedCompact (compact)
open CurlPrefixes (words)
open OutputEscapes (decode next)
open SeedApproval (guard)
open ReverseWindow (width Clean)
open OutputCuts (scan)
open ReverseCursor (Cursor Raw Valid empty prepend)
open ReverseEscape (Boundary)

open ReverseStep (Trio Ready Exact chain move)
open EscapeRestarts (allStarts after)

def literal (b : UInt8) := b != 92

def walk (c : Codecs) (k : Credentials) (n : Nat) : Bytes → Option Trio
  | [] => some ⟨empty,empty,empty⟩
  | _ :: xs =>
    let gap := xs.takeWhile literal
    let rest := xs.dropWhile literal
    (walk c k n rest).bind (move c k n gap (rest.take 6))
termination_by bs => bs.length
decreasing_by
  have h := (List.dropWhile_suffix (l := xs) literal).length_le
  simp only [List.length_cons]
  omega

def run (c : Codecs) (k : Credentials) (raw : Bytes) :=
  let gap := raw.takeWhile literal
  let rest := raw.dropWhile literal
  (walk c k raw.length rest).bind fun old => prepend c k raw.length gap [] old.here

variable {c : Codecs} {k : Credentials} {n : Nat} {gap rest raw : Bytes}

theorem plain (xs : Bytes) : 92 ∉ xs.takeWhile literal := by
  intro hit
  have no := List.all_eq_true.mp (List.all_takeWhile (l := xs) (p := literal)) _ hit
  contradiction

theorem slash (xs : Bytes) : Boundary (xs.dropWhile literal) := by
  have h := List.head?_dropWhile_not literal xs
  cases e : xs.dropWhile literal with
  | nil => exact .inl rfl
  | cons a t =>
    simp [e,literal] at h
    exact .inr ⟨t,by rw [h]⟩

theorem skip (h : 92 ∉ gap) {test : Bytes → Bool} :
    after test (gap ++ rest) = after test rest := by
  induction gap with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [after,Ne.symm h.1,ih h.2]

theorem all (h : 92 ∉ gap) :
    (allStarts (guard c k) rest = true ∧ guard c k (gap ++ rest) = true) ↔
      allStarts (guard c k) (gap ++ rest) = true := by
  constructor
  · rintro ⟨ok,a⟩
    rw [allStarts,Bool.and_eq_true,skip h]
    exact ⟨a,(Bool.and_eq_true_iff.mp ok).2⟩
  · intro ok
    have sub := (EscapeRestarts.exhaustive (fun _ _ => EscapeRestarts.tail)).mp ok
    exact ⟨(EscapeRestarts.exhaustive (fun _ _ => EscapeRestarts.tail)).mpr fun r h =>
      sub r (h.trans (List.suffix_append ..)),(Bool.and_eq_true_iff.mp ok).1⟩

theorem combine (h : 92 ∉ gap) :
    (allStarts (guard c k) rest = true ∧ guard c k (gap ++ rest) = true ∧
      guard c k ((gap ++ rest).drop (next 92 (gap ++ rest)).1) = true ∧
      guard c k (92 :: (gap ++ rest)) = true) ↔
      allStarts (guard c k) (92 :: (gap ++ rest)) = true := by
  have both : allStarts (guard c k) (92 :: (gap ++ rest)) = true ↔
      guard c k (92 :: (gap ++ rest)) = true ∧ allStarts (guard c k) (gap ++ rest) = true := by
    simp [allStarts,after]
  rw [both]
  constructor
  · rintro ⟨tail,mid,_,head⟩
    exact ⟨head,(all h).mp ⟨tail,mid⟩⟩
  · rintro ⟨head,other⟩
    have sub := (EscapeRestarts.exhaustive (fun _ _ => EscapeRestarts.tail)).mp other
    exact ⟨((all h).mpr other).1,((all h).mpr other).2,sub _ (List.drop_suffix ..),head⟩

theorem join (h : 92 ∉ gap) (bound : Boundary rest)
    (base : Raw c k n (92 :: (gap ++ rest)))
    (ih : Exact (walk c k n rest) (Ready c k n rest) (allStarts (guard c k) rest = true)) :
    Exact ((walk c k n rest).bind (move c k n gap (rest.take 6)))
      (Ready c k n (92 :: (gap ++ rest))) (allStarts (guard c k) (92 :: (gap ++ rest)) = true) := by
  exact ReverseStep.replace (combine h) (chain ih fun _ old _ => ReverseStep.moved h bound base old)

theorem walked {raw : Bytes} (bound : Boundary raw) (base : Raw c k n raw) :
    Exact (walk c k n raw) (Ready c k n raw) (allStarts (guard c k) raw = true) := by
  rcases bound with rfl|⟨xs,rfl⟩
  · rw [walk]
    have v := ReverseCursor.initial base
    refine ⟨?_,fun _ => ⟨_,rfl⟩⟩
    intro out ok
    cases ok
    exact ⟨⟨v,v,fun _ eq => by contradiction⟩,Bool.and_eq_true_iff.mpr ⟨v.pass base,rfl⟩⟩
  · have sub := (List.dropWhile_suffix (l := xs) literal).trans (List.suffix_cons 92 _)
    have ih := walked (slash xs) (base.sub sub.isInfix)
    have b : Raw c k n (92 :: (xs.takeWhile literal ++ xs.dropWhile literal)) := by
      rwa [List.takeWhile_append_dropWhile]
    have h := join (plain xs) (slash xs) b ih
    rw [List.takeWhile_append_dropWhile] at h
    rw [walk]
    exact h
termination_by raw.length
decreasing_by
  have h := (List.dropWhile_suffix (l := xs) literal).length_le
  subst raw
  exact Nat.lt_succ_of_le h

theorem complete (base : Raw c k raw.length raw) :
    Exact (run c k raw) (Valid c k raw.length raw) (allStarts (guard c k) raw = true) := by
  have b : Raw c k raw.length (raw.takeWhile literal ++ raw.dropWhile literal) := by
    rwa [List.takeWhile_append_dropWhile]
  have ih := walked (slash raw) (base.sub (List.dropWhile_suffix _).isInfix)
  have h := ReverseStep.replace (all (plain raw)) (chain
    (f := fun old => prepend c k raw.length (raw.takeWhile literal) [] old.here) ih
    fun _ old _ => ReverseStep.extend (ReverseCursor.gap (plain raw)) b old.here)
  rw [List.takeWhile_append_dropWhile] at h
  exact h

end SoraSwap.ReverseSweep

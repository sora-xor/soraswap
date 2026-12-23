/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentGuard

/-! Retain enough compact bytes from each possible restart on a line
to detect a Base64 frame crossing a later physical line boundary. -/
namespace SoraSwap.EventRestarts
open Privacy (Bytes)
open SigningBoundary (Seed)
open SeedFraming (patterns)
open SeedCompact (compact)
open OutputEscapes (decode)
open EventStream.Projection (suffix)

def pack (line : Bytes) := compact (decode line)

def Covers (tails : List Bytes) (history : Bytes) :=
  ∀ z, List.IsSuffix z history → z.length ≤ 44 →
    ∃ tail ∈ tails, List.IsSuffix z tail

def Safe (k : Seed) (history : Bytes) :=
  ∀ w ∈ patterns k, ¬ List.IsInfix w history

def Advance (k : Seed) (old fresh : List Bytes) (p : Bytes) :=
  Covers fresh p ∧
  ∀ t ∈ old, (p ≠ [] → Safe k (t ++ p.take 44)) ∧
    (p.length < 44 → Covers fresh (t ++ p))

def Good (k : Seed) (old : List Bytes) (xs : Bytes) :=
  ∀ y, List.IsSuffix y xs → Safe k (pack y) ∧ Covers old (pack y)

variable {k : Seed} {old fresh : List Bytes} {x y z p line : Bytes}

theorem split (sub : List.IsSuffix z (x ++ y)) :
    List.IsSuffix z y ∨ ∃ a, List.IsSuffix a x ∧ z = a ++ y := by
  obtain ⟨l,h⟩ := sub
  rcases List.append_eq_append_iff.mp h with ⟨a,first,second⟩|⟨a,_,second⟩
  · exact .inr ⟨a,⟨l,first.symm⟩,second⟩
  · exact .inl ⟨a,second.symm⟩

theorem carried (step : Advance k old fresh p) (before : Covers old x) :
    Covers fresh (x ++ p) := by
  intro z sub len
  rcases split sub with h | ⟨a,earlier,rfl⟩
  · exact step.1 _ h len
  · rw [List.length_append] at len
    by_cases nil : a = []
    · subst a
      rw [List.nil_append]
      exact step.1 _ (List.suffix_refl _) (by omega)
    have pos := List.length_pos_iff.mpr nil
    obtain ⟨t,m,front,eq⟩ := before a earlier (by omega)
    exact (step.2 t m).2 (by omega) _ ⟨front,by rw [← List.append_assoc,eq]⟩ (by
      rw [List.length_append]; exact len)

theorem clean (step : Advance k old fresh p) (before : Covers old x)
    (earlier : Safe k x) (current : Safe k p) : Safe k (x ++ p) := by
  by_cases nil : p = []
  · simpa [nil] using earlier
  intro w mem sub
  rcases List.infix_append_iff.mp sub with a|b|⟨l,r,rfl,pre,post⟩
  · exact earlier _ mem a
  · exact current _ mem b
  · have small := SeedWindow.small mem
    rw [List.length_append] at small
    obtain ⟨t,m,left⟩ := before l pre (by omega)
    apply (step.2 t m).1 nil _ mem
    refine List.infix_append_iff.mpr (.inr (.inr ⟨l,r,rfl,left,?_⟩))
    rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left (by omega)]
    exact List.prefix_iff_eq_take.mp post

theorem together (boundary : x = [] ∨ x.getLast? = some 10)
    (before : Good k old x) (current : Good k fresh line)
    (step : Advance k old fresh (pack line)) : Good k fresh (x ++ line) := by
  intro z sub
  rcases split sub with h|⟨a,earlier,rfl⟩
  · exact current _ h
  · by_cases empty : a = []
    · rw [empty,List.nil_append]
      exact current _ (List.suffix_refl _)
    have lf : a.getLast? = some 10 := by
      obtain ⟨head,rfl⟩ := earlier
      rcases a with _|⟨v,vs⟩
      · contradiction
      simpa [List.getLast?_append] using boundary
    have ready := before _ earlier
    have eq : pack (a ++ line) = pack a ++ pack line := by
      rw [pack,LineDecoding.append lf,SeedCompact.append]; rfl
    rw [eq]
    exact ⟨clean step ready.2 ready.1 (current _ (List.suffix_refl _)).1,carried step ready.2⟩

def starts : Bytes → List Bytes
  | [] => []
  | b :: rest => if b = 92 then pack rest :: starts rest else starts rest

theorem startsCover (first : Covers fresh (pack line))
    (other : ∀ b ∈ starts line, Covers fresh b) :
    ∀ r, List.IsSuffix r line → Covers fresh (pack r) := by
  induction line with
  | nil =>
    intro r sub
    have e : r = [] := by simpa using sub
    exact e.symm ▸ first
  | cons b bs ih =>
    have front : Covers fresh (pack bs) := by
      by_cases slash : b = 92
      · exact other _ (by simp [starts,slash])
      · intro z h len
        exact first z (h.trans (by
          rw [pack,pack,LineDecoding.decode_cons]
          have lit : OutputEscapes.next b bs = (0,[b]) := by simp [OutputEscapes.next,slash]
          rw [lit,SeedCompact.append]
          exact List.suffix_append ..)) len
    have more : ∀ x ∈ starts bs, Covers fresh x :=
      fun x m => other _ (by rw [starts]; split <;> simp [m])
    rintro r ⟨xs,eq⟩
    cases xs with
    | nil => rw [List.nil_append] at eq; exact eq.symm ▸ first
    | cons _ tail => exact ih front more _ ⟨tail,(List.cons.inj eq).2⟩

open CurlRelease.Projection (codecs)
open ResponseTokens (Codecs)
open SignerWire (credentials)

variable {c : Codecs} {s : String}

theorem checked (bound : SignerWire.Bound s k)
    (ok : FragmentGuard.check (codecs c) (credentials s) line = true)
    (first : Covers fresh (pack line)) (other : ∀ b ∈ starts line, Covers fresh b) :
    Good k fresh line := by
  intro y sub
  obtain ⟨_,t,sel,parse⟩ := SignerWire.enrolled (c := c) bound
  have pass := FragmentGuard.fragments.mp ok _ sub.isInfix
  have clean : SeedScreen.Screened k y := by
    simpa using SeedScreen.selectedKey pass sel parse
  exact ⟨ReverseWindow.block.mp clean.2,startsCover first other _ sub⟩

theorem reading (ok : Good k fresh x) (raw : SeedScreen.found k x = false)
    (inside : List.IsInfix y x) (how : CurlRelease.Reading y z) : SeedScreen.Hidden k z := by
  obtain ⟨l,r,rfl⟩ := inside
  have sub : List.IsSuffix (y ++ r) (l ++ y ++ r) := ⟨l,(List.append_assoc ..).symm⟩
  have safe : SeedScreen.Screened k (y ++ r) :=
    ⟨SeedScreen.sub raw sub.isInfix,ReverseWindow.block.mpr (ok _ sub).1⟩
  intro wire msg hit spell
  exact SeedScreen.protectedKey safe (List.prefix_append ..) how hit spell

end SoraSwap.EventRestarts

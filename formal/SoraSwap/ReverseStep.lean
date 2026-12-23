/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReverseEscape

/-! Carry three continuations at the next backslash, including the
suffix after its low surrogate when there is one. -/
namespace SoraSwap.ReverseStep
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

def Exact {α : Type} (act : Option α) (post : α → Prop) (passes : Prop) :=
  (∀ q, act = some q → post q ∧ passes) ∧ (passes → ∃ q, act = some q)

theorem chain {α β : Type} {x : Option α} {f : α → Option β} {A : α → Prop}
    {B : β → Prop} {p t : Prop} (first : Exact x A p)
    (thenDo : ∀ a, A a → p → Exact (f a) B t) :
    Exact (x.bind f) B (p ∧ t) := by
  constructor
  · intro y ok
    obtain ⟨a,ax,fy⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ha,hp⟩ := first.1 a ax
    obtain ⟨hb,ht⟩ := (thenDo a ha hp).1 y fy
    exact ⟨hb,hp,ht⟩
  · rintro ⟨hp,ht⟩
    obtain ⟨a,ax⟩ := first.2 hp
    rw [ax,Option.bind_some]
    exact (thenDo a (first.1 a ax).1 hp).2 ht

theorem replace {α : Type} {x : Option α} {A : α → Prop} {p t : Prop}
    (h : p ↔ t) (ok : Exact x A p) : Exact x A t := by
  rwa [← h]

structure Trio where
  here : Cursor
  after : Cursor
  low : Cursor

structure Ready (c : Codecs) (k : Credentials) (n : Nat) (rest : Bytes) (u : Trio) : Prop where
  here : Valid c k n rest u.here
  after : Valid c k n rest.tail u.after
  low : ∀ t, rest = 92 :: t → (next 92 t).1 = 5 → Valid c k n (t.drop 5) u.low

def following (c : Codecs) (k : Credentials) (n : Nat) (gap : Bytes)
    (u : Trio) (alt : Cursor) (d : Nat) : Option Cursor :=
  if d = 0 then some alt
  else if d = 11 then some u.low
  else if gap = [] then some u.after
  else prepend c k n (gap.drop d) [] u.here

def move (c : Codecs) (k : Credentials) (n : Nat) (gap look : Bytes) (u : Trio) :
    Option Trio := do
  let alt ← prepend c k n gap [] u.here
  let step := next 92 (gap ++ look)
  let q ← following c k n gap u alt step.1
  let r ← prepend c k n step.2 ((92 :: (gap ++ look)).take step.1) q
  return ⟨r,alt,if step.1 = 5 then q else empty⟩

variable {c : Codecs} {k : Credentials} {n : Nat} {q alt : Cursor} {u : Trio}
    {raw tail piece cut gap rest : Bytes}

theorem extend (step : ReverseCursor.Step c k raw tail piece cut)
    (base : Raw c k n raw) (v : Valid c k n tail q) :
    Exact (prepend c k n piece cut q) (Valid c k n raw) (guard c k raw = true) := by
  refine ⟨?_,ReverseCursor.accepts step base v⟩
  intro r ok
  have h := ReverseCursor.valid step base v ok
  exact ⟨h,h.pass base⟩

theorem saved (base : Raw c k n raw) (v : Valid c k n raw q) :
    Exact (some q) (Valid c k n raw) (guard c k raw = true) := by
  exact ⟨fun r e => by cases e; exact ⟨v,v.pass base⟩,fun _ => ⟨q,rfl⟩⟩

theorem resume (plain : 92 ∉ gap) (boundary : Boundary rest)
    (base : Raw c k n (gap ++ rest)) (old : Ready c k n rest u)
    (v : Valid c k n (gap ++ rest) alt) :
    let d := (next 92 (gap ++ rest)).1
    Exact (following c k n gap u alt d) (Valid c k n ((gap ++ rest).drop d))
      (guard c k ((gap ++ rest).drop d) = true) := by
  dsimp only [following]
  have sub := base.sub (List.drop_suffix (next 92 (gap ++ rest)).1 _).isInfix
  split
  · rename_i e
    apply saved sub
    simpa [e] using v
  split
  · rename_i e
    apply saved sub
    obtain ⟨len,t,eq,low⟩ := ReverseEscape.pair plain boundary e
    rw [e,List.drop_append,List.drop_eq_nil_of_le (by omega),len,eq]
    exact old.low t eq low
  split
  · rename_i e
    subst gap
    apply saved sub
    rcases boundary with rfl|⟨t,rfl⟩
    · exact old.after
    · exact old.after
  · rename_i notEmpty
    have enough := ReverseEscape.ordinary (gap := gap) boundary (by assumption) notEmpty
    rw [List.drop_append_of_le_length enough] at sub ⊢
    exact extend (ReverseCursor.gap (fun h => plain ((List.drop_suffix ..).subset h))) sub old.here

theorem finish (base : Raw c k n (92 :: tail)) (v : Valid c k n tail alt)
    (suffix : Valid c k n (tail.drop (next 92 tail).1) q) :
    Exact ((prepend c k n (next 92 tail).2 ((92 :: tail).take (next 92 tail).1) q).bind
      (fun r => some (Trio.mk r alt (if (next 92 tail).1 = 5 then q else empty))))
      (Ready c k n (92 :: tail)) (guard c k (92 :: tail) = true) := by
  have done := extend (ReverseCursor.single 92 tail) base suffix
  refine ⟨?_,?_⟩
  · intro out ok
    obtain ⟨r,pr,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
    obtain ⟨vr,pass⟩ := done.1 r pr
    refine ⟨⟨vr,v,?_⟩,pass⟩
    rintro t eq d
    cases eq
    simpa [d] using suffix
  · intro pass
    obtain ⟨r,h⟩ := done.2 pass
    rw [h,Option.bind_some]
    exact ⟨_,rfl⟩

theorem cutLook (plain : 92 ∉ gap) (boundary : Boundary rest) :
    (92 :: (gap ++ rest.take 6)).take (next 92 (gap ++ rest)).1 =
    (92 :: (gap ++ rest)).take (next 92 (gap ++ rest)).1 := by
  have enough := OutputCuts.consumed 92 (gap ++ rest.take 6)
  rw [ReverseEscape.look plain boundary] at enough
  have eq : 92 :: (gap ++ rest) = (92 :: (gap ++ rest.take 6)) ++ rest.drop 6 := by
    rw [List.cons_append,List.append_assoc,List.take_append_drop]
  rw [eq,List.take_append_of_le_length (by simp only [List.length_cons]; omega)]

theorem moved (plain : 92 ∉ gap) (boundary : Boundary rest)
    (base : Raw c k n (92 :: (gap ++ rest))) (old : Ready c k n rest u) :
    Exact (move c k n gap (rest.take 6) u) (Ready c k n (92 :: (gap ++ rest)))
      (guard c k (gap ++ rest) = true ∧
        guard c k ((gap ++ rest).drop (next 92 (gap ++ rest)).1) = true ∧
        guard c k (92 :: (gap ++ rest)) = true) := by
  have raw := base.sub (List.suffix_cons ..).isInfix
  simp only [move,ReverseEscape.look plain boundary,cutLook plain boundary,
    Bind.bind, pure, Pure.pure]
  exact chain (extend (ReverseCursor.gap plain) raw old.here) fun _ v _ =>
    chain (resume plain boundary raw old v) fun _ r _ => finish base v r

end SoraSwap.ReverseStep

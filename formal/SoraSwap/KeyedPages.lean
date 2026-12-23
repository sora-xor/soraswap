/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedRange

/-! Concatenate bounded, adjacent ranges at one schema and root. A page
ends at the next page's lower endpoint. The last page is unbounded. -/
namespace SoraSwap.KeyedPages
open StateRoot (Bytes Word)
open KeyedWorld (Row World Position Ordered rows root)
open KeyedInterval (Span)
open KeyedRange (Range Trusted)

structure Page where
  upper : Option Bytes
  proof : Range

def originals (pages : List Page) := pages.flatMap fun page => page.proof.data

def check (schema expected : Word) (table : Bytes) : Bytes → List Page → Bool
  | _,[] => false
  | lower,p::ps =>
    KeyedRange.verify schema expected ⟨table,lower,p.upper⟩ p.proof &&
    match p.upper with
    | none => ps.isEmpty
    | some high => check schema expected table high ps

def Safe (schema : Word) (db : World) (pages : List Page) :=
  Ordered db ∧ ∀ page ∈ pages, Trusted schema db page.proof

variable {schema : Word} {db : World} {pages : List Page} {table lower : Bytes}

theorem tail (safe : Safe schema db pages)
    (ok : check schema (root schema db) table lower pages = true) (x : Row) :
    x ∈ originals pages ↔
      x ∈ rows db ∧ x.pos.table = table ∧ ¬ x.pos.key < lower := by
  induction pages generalizing lower with
  | nil => contradiction
  | cons p ps ih =>
    rw [check,Bool.and_eq_true] at ok
    have complete := (KeyedRange.complete safe.1 (safe.2 p List.mem_cons_self) ok.1).2.2 x
    have right := ok.2
    change x ∈ p.proof.data ++ originals ps ↔ _
    rw [List.mem_append,complete]
    cases h : p.upper with
    | none =>
      rw [h] at right
      have endHere : ps = [] := List.isEmpty_iff.mp right
      simp [endHere,Span.inside,originals]
    | some high =>
      rw [h] at right
      have pass := ok.1
      simp only [KeyedRange.verify,Bool.and_eq_true,h,Option.all_some,decide_eq_true_eq] at pass
      have lt : lower < high := pass.1.1.1.1.1.2
      have rest := ih ⟨safe.1,fun y hy => safe.2 y (List.mem_cons_of_mem _ hy)⟩ right
      rw [rest]
      simp only [Span.inside,Option.all_some,decide_eq_true_eq]
      constructor
      · rintro (⟨mem,t,lo,_⟩|⟨mem,t,hi⟩)
        · exact ⟨mem,t,lo⟩
        · exact ⟨mem,t,fun smaller => hi (Trans.trans smaller lt)⟩
      · rintro ⟨mem,t,lo⟩
        by_cases side : x.pos.key < high
        · exact Or.inl ⟨mem,t,lo,side⟩
        · exact Or.inr ⟨mem,t,side⟩

theorem complete (safe : Safe schema db pages)
    (ok : check schema (root schema db) table [] pages = true) (x : Row) :
    x ∈ originals pages ↔ x ∈ rows db ∧ x.pos.table = table := by
  simpa using tail safe ok x

theorem unique {a b : Row} (sorted : Ordered db) (left : a ∈ rows db) (right : b ∈ rows db)
    (same : a.pos = b.pos) : a = b := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp left
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp right
  have irr (x : Position) : ¬ x.before x := by
    simp [Position.before,Std.lt_irrefl]
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have no := KeyedInterval.ordered sorted atI atJ lt
    exact False.elim (irr _ (same ▸ no))
  · subst j
    exact Option.some.inj (atI.symm.trans atJ)
  · have no := KeyedInterval.ordered sorted atJ atI gt
    exact False.elim (irr _ (same ▸ no))

end SoraSwap.KeyedPages

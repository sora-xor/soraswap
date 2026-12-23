/- SPDX-License-Identifier: Apache-2.0 -/
import NativePath

/-!
Group a linked physical journal by public entry. No request identifiers
or signing information are needed to recover the group boundaries, given
the ordered lists of physical instructions and exact ledger agreement.
-/
namespace SoraSwap.NativeSlice

open Iroha (LedgerEvent)
open NativeEffects (Segment principal)
open NativeScale (Layout)
open AssetAccess (Entry Op)

abbrev Order := Entry × List LedgerEvent
abbrev Slice := Entry × List Segment

def orders (xs : List Slice) : List Order := xs.map fun x => (x.1,principal x.2)
def rows (xs : List Slice) := xs.flatMap Prod.snd

/-- The caller checks agreement of the full ledger before using the cut. -/
def cut : List Order → List Segment → List Slice
  | [], _ => []
  | (e,ops) :: rest, rs =>
    (e,rs.take ops.length) :: cut rest (rs.drop ops.length)

theorem group (xs : List Order) (rs : List Segment)
    (agree : xs.flatMap Prod.snd = principal rs) :
    rows (cut xs rs) = rs ∧ orders (cut xs rs) = xs := by
  induction xs generalizing rs with
  | nil =>
    have empty := congrArg List.length agree
    simp [principal] at empty
    obtain rfl := List.length_eq_zero_iff.mp empty.symm
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨e,ops⟩ := x
    rw [List.flatMap_cons] at agree
    obtain ⟨first,last,rfl,h,t⟩ := List.map_eq_append_iff.mp agree.symm
    have len : ops.length = first.length := by simpa using congrArg List.length h.symm
    obtain ⟨r,o⟩ := ih last t.symm
    simp only [cut,len,List.take_left,List.drop_left]
    change first ++ rows (cut xs last) = _ ∧
      (e,principal first) :: orders (cut xs last) = _
    rw [r,o,principal,h]
    exact ⟨rfl,rfl⟩

theorem recover (xs : List Slice) : cut (orders xs) (rows xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cut ((x.1,principal x.2) :: orders xs) (x.2 ++ rows xs) = x :: xs
    simp only [cut,principal,List.length_map,List.take_left,List.drop_left,ih]

/-- Repeated identical postings do not determine call boundaries. The
    ordered per-call lists disambiguate two cuts of the same three rows. -/
theorem repeated (e : Entry) (r : Segment) :
    let x : List Slice := [(e,[r]),(e,[r,r])]
    let y : List Slice := [(e,[r,r]),(e,[r])]
    rows x = rows y ∧ orders x ≠ orders y ∧
      cut (orders x) (rows y) = x ∧ cut (orders y) (rows x) = y := by
  dsimp only
  refine ⟨rfl,?_,recover _,recover _⟩
  intro eq
  have len := congrArg (fun z => (z.map fun a => a.2.length)) eq
  simp [orders,principal] at len

theorem agreement (xs : List Slice) :
    (orders xs).flatMap Prod.snd = principal (rows xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change principal x.2 ++ (orders xs).flatMap Prod.snd = principal (x.2 ++ rows xs)
    rw [ih,principal,principal,principal,List.map_append]

def kind : LedgerEvent → Option Op
  | .move .. => some .transfer
  | .define .. => some .register
  | .mint .. => some .mint
  | .burn .. => some .burn
  | .account .. | .relocate .. | .retire .. => none

def admissible (table : List AssetPath.Rule) (x : Order) : Bool :=
  match x.2.mapM kind with
  | none => false
  | some ks => !ks.isEmpty && AssetPath.matchesRule table x.1 ks

variable {n : Nat}

def translate (m : Layout n) (xs : List (Entry × List (Ledger.Op n))) : List Order :=
  xs.map fun x => (x.1,x.2.map m.event)

theorem translate_events (m : Layout n) (xs : List (Entry × List (Ledger.Op n))) :
    NativeScale.events m (xs.flatMap (fun x => x.2.map (x.1, ·))) =
    (translate m xs).flatMap Prod.snd := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [NativeScale.events,translate,List.flatMap_cons,List.map_append,List.map_cons,
      List.map_map,Function.comp_def] at ih ⊢
    rw [ih]

theorem kinds (m : Layout n) (ops : List (Ledger.Op n)) :
    (ops.map m.event).mapM kind = some (AssetPath.kinds ops) := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    have h : kind (m.event o) = some (AssetTrace.kind o.action) := by
      cases e : o.action <;> simp [Layout.event,kind,e,AssetTrace.kind]
    rw [List.map_cons,List.mapM_cons,h,ih]
    rfl

theorem valid (table : List AssetPath.Rule) (m : Layout n)
    (xs : List (Entry × List (Ledger.Op n))) (nonempty : ∀ x ∈ xs, x.2 ≠ []) :
    (translate m xs).all (admissible table) =
      xs.all (fun x => AssetPath.matchesRule table x.1 (AssetPath.kinds x.2)) := by
  rw [translate,List.all_map]
  have same : ∀ x ∈ xs, admissible table (x.1,x.2.map m.event) =
      AssetPath.matchesRule table x.1 (AssetPath.kinds x.2) := by
    intro x mem
    have h := nonempty x mem
    rw [admissible,kinds]
    simp [AssetPath.kinds,h]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Function.comp_def]
  exact ⟨fun h x mem => (same x mem).symm.trans (h x mem),
    fun h x mem => (same x mem).trans (h x mem)⟩

end SoraSwap.NativeSlice

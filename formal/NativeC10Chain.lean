/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Identity

/-!
Walk an immutable snapshot from the selected root to the queued leaf.
The next caller comes from the current validated parent binding.
-/
namespace SoraSwap.NativeC10Chain
open Iroha (AccountId)
open NativeC10Identity (Catalog Snapshot World inspect Live)

def walk (catalog : Catalog) (w : World) : Bool → AccountId → List Snapshot → Option AccountId
  | _,caller,[] => some caller
  | nested,caller,x :: xs => do
    guard (x.caller = caller)
    let subject ← inspect catalog w nested x
    walk catalog w true subject xs

inductive Linked (catalog : Catalog) (w : World) :
    Bool → AccountId → List Snapshot → AccountId → Prop where
  | done (nested a) : Linked catalog w nested a [] a
  | next {nested a x b xs c} (caller : x.caller = a)
      (step : Live catalog w nested x b) (tail : Linked catalog w true b xs c) :
      Linked catalog w nested a (x :: xs) c

variable {catalog : Catalog} {w v : World} {nested : Bool} {a b c : AccountId}
  {xs ys : List Snapshot} {x y : Snapshot}

theorem checked :
    walk catalog w nested a xs = some c ↔ Linked catalog w nested a xs c := by
  induction xs generalizing nested a with
  | nil =>
    constructor
    · simp only [walk,Option.some.injEq]
      rintro rfl
      exact .done _ _
    · intro h; cases h; rfl
  | cons x xs ih =>
    constructor
    · intro h
      by_cases caller : x.caller = a
      · simp [walk,guard,caller,Option.bind_eq_some_iff] at h
        obtain ⟨b,step,tail⟩ := h
        exact .next caller (NativeC10Identity.accepted.mp step) (ih.mp tail)
      · simp [walk,guard,caller] at h; cases h
    · intro h
      cases h with
      | next caller step tail =>
        simp [walk,guard,caller,NativeC10Identity.accepted.mpr step,ih.mpr tail]

theorem Linked.cut (h : Linked catalog w nested a (xs ++ ys) c) :
    ∃ mid, Linked catalog w nested a xs mid ∧
      Linked catalog w (nested || !xs.isEmpty) mid ys c := by
  induction xs generalizing nested a with
  | nil => exact ⟨a,.done _ _,by simpa using h⟩
  | cons x xs ih =>
    cases h with
    | next caller step tail =>
      obtain ⟨mid,before,after⟩ := ih tail
      exact ⟨mid,.next caller step before,by simpa using after⟩

theorem Linked.position (h : Linked catalog w nested a (xs ++ x :: ys) c) :
    ∃ mid, Linked catalog w nested a xs x.caller ∧
      Live catalog w (nested || !xs.isEmpty) x mid ∧ Linked catalog w true mid ys c := by
  obtain ⟨_,first,last⟩ := h.cut
  cases last with
  | next caller step tail => exact ⟨_,caller.symm ▸ first,step,tail⟩

theorem Linked.adjacent (h : Linked catalog w nested a (xs ++ x :: y :: ys) c) :
    Live catalog w (nested || !xs.isEmpty) x y.caller ∧
    ∃ subject, Live catalog w true y subject := by
  obtain ⟨_,_,here,tail⟩ := h.position
  cases tail with
  | next caller leaf _ => exact ⟨caller.symm ▸ here,_,leaf⟩

theorem Linked.final (h : Linked catalog w nested a (xs ++ [x]) c) :
    Live catalog w (nested || !xs.isEmpty) x c := by
  obtain ⟨_,_,last,stop⟩ := h.position
  cases stop
  exact last

/-- The next snapshot fixes the parent subject. At the leaf the queued
effect authority fixes the subject directly. -/
theorem Linked.rechecked (before : Linked catalog w nested a (xs ++ x :: ys) c)
    (after : Linked catalog v nested a (xs ++ x :: ys) c) :
    ∃ subject, Live catalog w (nested || !xs.isEmpty) x subject ∧
      Live catalog v (nested || !xs.isEmpty) x subject ∧
      w.binding x.address = v.binding x.address ∧
      w.current x.address = v.current x.address ∧ w.reverse x.address = v.reverse x.address := by
  have both : ∃ subject, Live catalog w (nested || !xs.isEmpty) x subject ∧
      Live catalog v (nested || !xs.isEmpty) x subject := by
    cases ys with
    | nil => exact ⟨_,before.final,after.final⟩
    | cons y rest => exact ⟨_,before.adjacent.1,after.adjacent.1⟩
  obtain ⟨subject,one,two⟩ := both
  have stable := one.stable two
  exact ⟨subject,one,two,one.binding.trans two.binding.symm,stable.1,stable.2.1⟩

theorem Linked.root (h : Linked catalog w false a (x :: xs) c) :
    x.caller = a ∧ ∃ subject, Live catalog w false x subject ∧
      Linked catalog w true subject xs c := by
  cases h with
  | next caller step tail => exact ⟨caller,_,step,tail⟩

end SoraSwap.NativeC10Chain

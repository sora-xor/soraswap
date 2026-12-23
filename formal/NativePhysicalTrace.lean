/- SPDX-License-Identifier: Apache-2.0 -/
import NativeAuxiliary

/-!
Recover the ordered positive postings and registrations from a complete
physical trace, including their precise positions. Account writes and
zero quantities remain in replay, even though the projection drops them.
-/
namespace SoraSwap.NativePhysicalTrace

open Iroha (LedgerEvent replay)
open NativeEffects (Segment trace principal)
open NativeHandlerSegments (Segmented)
open NativePosting (Tagged full extras mark auxiliary)
open Native (debit)
open NativeAuxiliary (Allowed)

def relevant : LedgerEvent → Bool
  | .move _ _ q | .burn _ q | .mint _ q => decide (0 < q)
  | .account .. => false
  | .define .. | .retire .. | .relocate .. => true

variable {l v : Iroha.Ledger} {rows : List Segment} {e : LedgerEvent}
  {pre post : List LedgerEvent}

private theorem quiet {xs : List Tagged} (ok : replay (full xs) l = .ok v)
    (allowed : ∀ x ∈ extras xs, Allowed x) (zero : ∀ k, auxiliary debit k l xs = 0) :
    ∀ x ∈ extras xs, relevant x = false := by
  induction xs generalizing l with
  | nil => simp [extras]
  | cons tagged rest ih =>
    obtain ⟨b,x⟩ := tagged
    obtain ⟨mid,step,tail⟩ := Iroha.replay_cons_ok (e := x) ok
    cases b
    · simp only [auxiliary,step,Bool.false_eq_true,ite_false,Nat.add_eq_zero_iff] at zero
      intro y mem
      rcases List.mem_cons.mp mem with rfl | later
      · have kind := allowed y (.head _)
        cases y with
        | move src dst q | burn src q =>
          have empty : q = 0 := by simpa [debit] using (zero src).1
          simp [relevant,empty]
        | account => rfl
        | _ => contradiction
      · exact ih tail (fun y h => allowed y (.tail _ h)) (fun k => (zero k).2) y later
    · simp only [auxiliary,step,ite_true,Nat.zero_add] at zero
      exact ih tail allowed zero

/-- No accepted extra event can be a positive movement or burn, even
    if it is immediately refunded or both keys coincide. -/
theorem no_extras (h : Segmented l rows v) (zero : ∀ k, auxiliary debit k l (mark rows) = 0) :
    ∀ e ∈ extras (mark rows), relevant e = false := by
  exact quiet (v := v) (by rw [NativePosting.full_mark]; exact h.replayed)
    (NativeAuxiliary.fenced h) zero

private def Clean (r : Segment) : Prop :=
  r.prior.filter relevant = [] ∧ relevant r.operation = true ∧ r.later.filter relevant = []

private theorem clean (h : Segmented l rows v) (zero : ∀ k, auxiliary debit k l (mark rows) = 0)
    (positive : ∀ e ∈ principal rows, relevant e = true) : ∀ r ∈ rows, Clean r := by
  intro r mem
  have skip (x : LedgerEvent) (around : x ∈ r.prior ∨ x ∈ r.later) : ¬ relevant x = true := by
    suffices x ∈ extras (mark rows) by rw [no_extras h zero x this]; decide
    apply List.mem_map.mpr
    refine ⟨(false,x),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨r,mem,?_⟩
    simp [around]
  exact ⟨List.filter_eq_nil_iff.mpr (fun x hx => skip x (.inl hx)),
    positive _ (List.mem_map_of_mem mem),List.filter_eq_nil_iff.mpr (fun x hx => skip x (.inr hx))⟩

private theorem filtered (keep : ∀ r ∈ rows, Clean r) :
    (trace rows).filter relevant = principal rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨prior,main,later⟩ := keep r (.head _)
    change (r.trace ++ trace rows).filter relevant = r.operation :: principal rows
    simp [Segment.trace,prior,main,later,ih (fun x h => keep x (.tail _ h))]

theorem exact_trace (h : Segmented l rows v) (zero : ∀ k, auxiliary debit k l (mark rows) = 0)
    (positive : ∀ e ∈ principal rows, relevant e = true) :
    (trace rows).filter relevant = principal rows := by
  exact filtered (clean h zero positive)

/-- An occurrence of a kept event cannot land inside a discarded prefix. -/
private theorem strip {xs ys : List LedgerEvent}
    (drop : xs.filter relevant = []) (atEvent : xs ++ ys = pre ++ e :: post)
    (keep : relevant e = true) :
    ∃ before, pre = xs ++ before ∧ ys = before ++ e :: post := by
  rcases List.append_eq_append_iff.mp atEvent with found | ⟨rest,eq,tail⟩
  · exact found
  cases rest with
  | nil => exact ⟨[],by simpa using eq.symm,tail.symm⟩
  | cons x more =>
    obtain ⟨rfl,_⟩ := List.cons.inj tail
    exact False.elim (List.filter_eq_nil_iff.mp drop _ (eq ▸ List.mem_append_right _ (.head _)) keep)

private theorem locate (cleaned : ∀ r ∈ rows, Clean r)
    (atEvent : trace rows = pre ++ e :: post) (keep : relevant e = true) :
    ∃ left r right, rows = left ++ r :: right ∧ pre = trace left ++ r.prior ∧
      r.operation = e ∧ post = r.later ++ trace right := by
  induction rows generalizing pre with
  | nil => simp [trace] at atEvent
  | cons r rows ih =>
    obtain ⟨prior,_,later⟩ := cleaned r (.head _)
    change (r.prior ++ r.operation :: r.later) ++ trace rows = _ at atEvent
    rw [List.append_assoc,List.cons_append] at atEvent
    obtain ⟨before,prefixEq,tail⟩ := strip prior atEvent keep
    cases before with
    | nil =>
      obtain ⟨head,last⟩ := List.cons.inj tail
      exact ⟨[],r,rows,rfl,by simpa [trace] using prefixEq,head,last.symm⟩
    | cons x xs =>
      obtain ⟨rfl,rest⟩ := List.cons.inj tail
      obtain ⟨before,skip,suffixEq⟩ := strip later rest keep
      obtain ⟨left,s,right,split,start,op,endEq⟩ :=
        ih (fun y h => cleaned y (.tail _ h)) suffixEq
      refine ⟨r :: left,s,right,by rw [List.cons_append,split],?_,op,endEq⟩
      change pre = (r.trace ++ trace left) ++ s.prior
      simp [Segment.trace,prefixEq,skip,start]

/-- Recover the position from the *physical* prefix and suffix, even for
    repeated equal events. Their filtered forms are the corresponding
    parts of the ordered principal journal. -/
theorem split (h : Segmented l rows v) (zero : ∀ k, auxiliary debit k l (mark rows) = 0)
    (positive : ∀ e ∈ principal rows, relevant e = true)
    (atEvent : trace rows = pre ++ e :: post) (keep : relevant e = true) :
    ∃ left r right, rows = left ++ r :: right ∧ pre = trace left ++ r.prior ∧
      r.operation = e ∧ post = r.later ++ trace right ∧
      pre.filter relevant = principal left ∧ post.filter relevant = principal right := by
  have all := clean h zero positive
  obtain ⟨left,r,right,eq,before,main,after⟩ := locate all atEvent keep
  refine ⟨left,r,right,eq,before,main,after,?_⟩
  rw [eq] at all
  obtain ⟨prior,_,later⟩ := all r (List.mem_append_right _ (.head _))
  have first := filtered (rows := left) (fun x hx => all x (List.mem_append_left _ hx))
  have last := filtered (rows := right) (fun x hx => all x (List.mem_append_right _ (.tail _ hx)))
  simp [before,after,first,last,prior,later]

end SoraSwap.NativePhysicalTrace

open Lean in
run_elab do
  for name in #[`SoraSwap.NativePhysicalTrace.no_extras, `SoraSwap.NativePhysicalTrace.exact_trace,
      `SoraSwap.NativePhysicalTrace.split] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked strict physical trace projection and exact event positions"

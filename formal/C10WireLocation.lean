/- SPDX-License-Identifier: Apache-2.0 -/
import C10WirePayments

namespace WireLocation
open SoraSwap
open NativeScale (Layout)
open NativePosting (Tagged selected)
open PostedHistory (Batch)
open CodeC10Privacy (Channel)
open Iroha (LedgerEvent)
open Ledger (Op)
set_option Elab.async false

variable {n : Nat} {layout : Layout n} {ts : List Tagged} {bs : List (Batch n)}
  {order : List (Option Channel)} {e : LedgerEvent} {left right : List Tagged} {k i x : Nat}
  {b : Batch n} {op : Op n}

/-- The global principal index of the operation at local index i of
batch k. Empty batches would consume a receipt slot and no event slot. -/
def index (bs : List (Batch n)) (k i : Nat) :=
  ((bs.take k).flatMap Batch.ops).length + i

theorem forward (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    (bs.flatMap Batch.ops)[index bs k i]? = some op := by
  induction bs generalizing k with
  | nil => simp at slot
  | cons head tail ih =>
    cases k with
    | zero =>
      cases Option.some.inj slot
      have bound := (List.getElem?_eq_some_iff.mp atOp).choose
      simpa only [List.flatMap_cons,index,List.take_zero,List.flatMap_nil,
        List.length_nil,Nat.zero_add,List.getElem?_append_left bound] using atOp
    | succ k =>
      have hit := ih (k := k) slot
      have size : index (head :: tail) (k+1) i = head.ops.length + index tail k i := by
        simp [index,Nat.add_assoc]
      rw [size,List.flatMap_cons,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hit

theorem backward (hit : (bs.flatMap Batch.ops)[x]? = some op) :
    ∃ k i : Nat, ∃ b, bs[k]? = some b ∧ b.ops[i]? = some op ∧ index bs k i = x := by
  induction bs generalizing x with
  | nil => simp at hit
  | cons head tail ih =>
    rw [List.flatMap_cons,List.getElem?_append] at hit
    split at hit
    · exact ⟨0,x,head,rfl,hit,by simp [index]⟩
    · rename_i bound
      obtain ⟨k,i,b,pos,atOp,count⟩ := ih hit
      refine ⟨k+1,i,b,pos,atOp,?_⟩
      have size : index (head :: tail) (k+1) i = head.ops.length + index tail k i := by
        simp [index,Nat.add_assoc]
      rw [size,count]
      omega

theorem physical (hit : (selected ts)[x]? = some e) :
    ∃ left right, ts = left ++ (true,e) :: right ∧ (selected left).length = x := by
  induction ts generalizing x with
  | nil => simp [selected] at hit
  | cons h rest ih =>
    rcases h with ⟨flag,ev⟩
    cases flag with
    | false =>
      obtain ⟨pre,post,eq,count⟩ := ih (x := x) hit
      exact ⟨(false,ev) :: pre,post,by rw [eq]; rfl,count⟩
    | true =>
      cases x with
      | zero =>
        cases Option.some.inj hit
        exact ⟨[],rest,rfl,rfl⟩
      | succ x =>
        obtain ⟨pre,post,eq,count⟩ := ih (x := x) hit
        exact ⟨(true,ev) :: pre,post,by rw [eq]; rfl,congrArg Nat.succ count⟩

theorem selectedAt (split : ts = left ++ (true,e) :: right) :
    (selected ts)[(selected left).length]? = some e := by
  rw [split,NativePosting.selected_append,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem fromEvent (ordered : selected ts = NativeC10Series.entries layout bs)
    (split : ts = left ++ (true,e) :: right) :
    ∃ k i : Nat, ∃ b op, bs[k]? = some b ∧ b.ops[i]? = some op ∧
      index bs k i = (selected left).length ∧ layout.event op = e := by
  have hit := selectedAt split
  rw [ordered,NativeC10Series.entries,List.getElem?_map] at hit
  obtain ⟨op,whereOp,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨k,i,b,slot,atOp,count⟩ := backward whereOp
  exact ⟨k,i,b,op,slot,atOp,count,eq⟩

theorem toEvent (ordered : selected ts = NativeC10Series.entries layout bs)
    (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    ∃ left right, ts = left ++ (true,layout.event op) :: right ∧
      (selected left).length = index bs k i := by
  apply physical
  rw [ordered,NativeC10Series.entries,List.getElem?_map,forward slot atOp]
  rfl

theorem earlier {l j : Nat} (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op)
    (order : k < l) : index bs k i < index bs l j := by
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp slot
  have limit : i < b.ops.length := (List.getElem?_eq_some_iff.mp atOp).choose
  have split : bs.take l = (bs.take k ++ [b]) ++ (bs.drop (k+1)).take (l-(k+1)) := by
    conv =>
      lhs
      rw [show l = (k+1) + (l-(k+1)) by omega,List.take_add,List.take_succ_eq_append_getElem bound,eq]
  unfold index
  rw [split,List.flatMap_append,List.flatMap_append,List.length_append,List.length_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  omega

theorem unique {l j : Nat} {a : Batch n} {other : Op n}
    (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op)
    (next : bs[l]? = some a) (second : a.ops[j]? = some other)
    (same : index bs k i = index bs l j) :
    k = l ∧ i = j ∧ b = a ∧ op = other := by
  have eq : k = l := by
    rcases Nat.lt_trichotomy k l with h|h|h
    · exact False.elim ((Nat.ne_of_lt (earlier (j := j) slot atOp h)) same)
    · exact h
    · exact False.elim ((Nat.ne_of_lt (earlier (j := i) next second h)) same.symm)
  cases eq
  cases Nat.add_left_cancel same
  cases Option.some.inj (slot.symm.trans next)
  exact ⟨rfl,rfl,rfl,Option.some.inj (atOp.symm.trans second)⟩

theorem position (aligned : (selected left).length = index bs k i)
    (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    (bs.flatMap Batch.ops).drop (selected left).length =
      op :: (bs.flatMap Batch.ops).drop ((selected left).length + 1) := by
  rw [aligned]
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp (forward slot atOp)
  rw [List.drop_eq_getElem_cons bound,eq]

open Lean in
run_elab do
  for name in #[`WireLocation.forward,
      `WireLocation.backward,
      `WireLocation.physical,
      `WireLocation.selectedAt,
      `WireLocation.fromEvent,
      `WireLocation.toEvent,
      `WireLocation.earlier,
      `WireLocation.unique,
      `WireLocation.position] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireLocation

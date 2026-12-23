/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperands

/-!
The preparation log names a single argument table by its base and
byte offsets. Its words cover exactly the requested allocation. Replay
updates a word at a time, without constraints on prior table contents.
The interpretation of pointers and success of allocation stay external.
-/
namespace SoraSwap.CodeTables
open CodeRegisters (Algebra Bank Store prepare)
open CodeOperands (Shape Matches Ready)
open CodeImage (File)

variable {α : Type} {a : Algebra α} {x : Shape} {b : Bank α}

structure Layout (a : Algebra α) (x : Shape) (b : Bank α) : Prop where
  absent : x.inputs = 0 → b.reg 12 = a.number 0 ∧ b.alloc = [] ∧ b.stores = []
  present : 0 < x.inputs → b.alloc = [a.number (8*x.inputs)] ∧
    b.reg 12 = a.allocate (a.number (8*x.inputs))
  count : b.stores.length = x.inputs
  slot : ∀ i (h : i < b.stores.length), b.stores[i].base = b.reg 12 ∧ b.stores[i].offset = 8*i
  bounded : ∀ w ∈ b.stores, w.base = b.reg 12 ∧ w.offset % 8 = 0 ∧ w.offset + 8 ≤ 8*x.inputs
  disjoint : b.stores.Pairwise (fun u v => u.offset + 8 ≤ v.offset)
  unique : (b.stores.map Store.offset).Nodup
  bytes : ∀ p, p < 8*x.inputs ↔ ∃ w ∈ b.stores, w.offset ≤ p ∧ p < w.offset + 8

theorem layout (h : Matches a x b) : Layout a x b := by
  obtain ⟨_,_,base,_,_,_,alloc,log⟩ := h
  have count : b.stores.length = x.inputs := by
    simpa only [CodeOperands.Stores,List.length_map,List.length_range] using congrArg List.length log
  have slot (i : Nat) (hi : i < b.stores.length) :
      b.stores[i].base = b.reg 12 ∧ b.stores[i].offset = 8*i := by
    have lt : i < x.inputs := count ▸ hi
    have eq := congrArg (fun l => l[i]?) log
    simpa only [CodeOperands.Stores,List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_range lt,Option.map_some,Option.some.injEq,Prod.mk.injEq,base] using eq
  have disjoint : b.stores.Pairwise (fun u v => u.offset + 8 ≤ v.offset) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [(slot i hi).2,(slot j hj).2]
    omega
  refine ⟨?_,?_,count,slot,?_,disjoint,?_,?_⟩
  · intro empty
    simp [base,alloc,CodeOperands.args,CodeOperands.sizes,empty,List.length_eq_zero_iff.mp
      (count.trans empty)]
  · intro pos
    simp [base,alloc,CodeOperands.args,CodeOperands.sizes,Nat.ne_of_gt pos]
  · intro w mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [(slot i hi).2]
    exact ⟨(slot i hi).1,by omega,by omega⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact disjoint.imp (by intro u v lt; omega)
  · intro p
    constructor
    · intro lt
      have hi : p / 8 < b.stores.length := by omega
      refine ⟨_,List.getElem_mem hi,?_⟩
      rw [(slot _ hi).2]
      omega
    · rintro ⟨w,mem,_,lt⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [(slot i hi).2] at lt
      omega

/-- Words indexed by base and relative byte offset of the word start. -/
abbrev Table (α : Type) := α → Nat → α

section
variable [DecidableEq α]

def write (t : Table α) (w : Store α) : Table α :=
  fun base p => if base = w.base ∧ p = w.offset then w.value else t base p

def replay (t : Table α) (log : List (Store α)) : Table α := log.foldl write t

theorem untouched (t : Table α) (log : List (Store α)) (base : α) (p : Nat)
    (miss : ∀ w ∈ log, ¬ (base = w.base ∧ p = w.offset)) :
    replay t log base p = t base p := by
  induction log generalizing t with
  | nil => rfl
  | cons w ws ih =>
    change replay (write t w) ws base p = t base p
    rw [ih _ (fun v mem => miss v (List.mem_cons_of_mem _ mem)),write,
      ite_eq_right (miss w List.mem_cons_self)]

theorem stored (t : Table α) {log : List (Store α)} {w : Store α}
    (unique : (log.map Store.offset).Nodup) (mem : w ∈ log) :
    replay t log w.base w.offset = w.value := by
  induction log generalizing t with
  | nil => contradiction
  | cons u us ih =>
    change replay (write t u) us w.base w.offset = w.value
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [untouched _ _ _ _ (by
        rintro v inside ⟨_,eq⟩
        exact unique.1 (List.mem_map.mpr ⟨v,inside,eq.symm⟩)),write,ite_eq_left ⟨rfl,rfl⟩]
    · exact ih _ unique.2 tail

structure Projection (x : Shape) (b : Bank α) (t : Table α) : Prop where
  read : ∀ i (h : i < b.stores.length), replay t b.stores (b.reg 12) (8*i) = b.stores[i].value
  values : (List.range x.inputs).map (fun i => replay t b.stores (b.reg 12) (8*i)) =
    b.stores.map Store.value
  frame : ∀ base p, base ≠ b.reg 12 ∨ p % 8 ≠ 0 ∨ 8*x.inputs ≤ p →
    replay t b.stores base p = t base p

theorem projection (h : Layout a x b) (t : Table α) : Projection x b t := by
  have read (i : Nat) (hi : i < b.stores.length) :
      replay t b.stores (b.reg 12) (8*i) = b.stores[i].value := by
    rw [← (h.slot i hi).1,← (h.slot i hi).2]
    exact stored t h.unique (List.getElem_mem hi)
  refine ⟨read,?_,?_⟩
  · apply List.ext_getElem (by simp only [List.length_map,List.length_range,h.count])
    intro i hi hj
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    exact read i (by simpa only [List.length_map] using hj)
  · intro base p outside
    apply untouched
    rintro w mem ⟨rfl,rfl⟩
    obtain ⟨eq,aligned,lt⟩ := h.bounded w mem
    exact outside.elim (· eq) (fun z => z.elim (· aligned) (by omega))

end

def Verified (f : File) (pc n : Nat) (x : Shape) :=
  ∀ (α : Type) (a : Algebra α), ∃ b, prepare f a pc n = some b ∧ Matches a x b ∧
    Layout a x b ∧ ∀ [DecidableEq α] (t : Table α), Projection x b t

theorem verified {f : File} {pc n : Nat} (h : Ready f pc n x) : Verified f pc n x := by
  intro α a
  obtain ⟨b,run,m⟩ := h.2.2 α a
  exact ⟨b,run,m,layout m,fun t => projection (layout m) t⟩

end SoraSwap.CodeTables

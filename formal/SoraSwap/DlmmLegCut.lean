/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmSeries

/-! Locate a principal cut in the ordered call stream. Use the start
of the next call on a shared boundary, except at the end of the stream.
A final cut is assigned to the last call. No call is invented for an
empty stream. -/
namespace SoraSwap.DlmmLegCut
open PostedHistory (Batch)
open DlmmSeries (principal)
open FundingLedger (book Funded)

variable {n : Nat} {bs : List (Batch n)} {b : Batch n} {i j k : Nat}

def start (bs : List (Batch n)) (j : Nat) := (principal (bs.take j)).length

def locate : List (Batch n) → Nat → Option (Nat × Nat)
  | [],_ => none
  | b::bs,i =>
    if i < b.ops.length ∨ bs = [] then
      if i ≤ b.ops.length then some (0,i) else none
    else (locate bs (i-b.ops.length)).map fun (j,k) => (j+1,k)

structure At (bs : List (Batch n)) (i j k : Nat) (b : Batch n) : Prop where
  row : bs[j]? = some b
  offset : i = start bs j + k
  within : k ≤ b.ops.length
  next : k < b.ops.length ∨ j+1 = bs.length

theorem accepted :
    locate bs i = some (j,k) ↔ ∃ b, At bs i j k b := by
  induction bs generalizing i j with
  | nil =>
    constructor
    · simp [locate]
    · rintro ⟨b,hit⟩
      have := hit.row
      simp at this
  | cons b bs ih =>
    have size : bs = [] ↔ bs.length = 0 := List.length_eq_zero_iff.symm
    cases j with
    | zero =>
      constructor
      · rw [locate]
        split
        · rename_i stop
          split
          · rename_i bound
            intro h
            cases Option.some.inj h
            exact ⟨b,rfl,(Nat.zero_add _).symm,bound,stop.imp_right (by intro e; rw [e]; rfl)⟩
          · simp
        · simp
      · rintro ⟨z,h⟩
        obtain ⟨row,offset,bound,stop⟩ := h
        cases Option.some.inj row
        simp [start,principal] at offset
        subst i
        rw [locate,ite_eq_left (by simpa using stop),ite_eq_left bound]
    | succ j =>
      have shift : start (b::bs) (j+1) = b.ops.length + start bs j := by
        simp [start,principal]
      constructor
      · rw [locate]
        split
        · split <;> simp
        · simp only [Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq,Nat.succ.injEq]
          rintro ⟨a,q,go,rfl,rfl⟩
          obtain ⟨x,row,eq,bound,stop⟩ := ih.mp go
          refine ⟨x,row,?_,bound,stop.imp_right (congrArg Nat.succ)⟩
          rw [shift]; omega
      · rintro ⟨x,row,eq,bound,stop⟩
        have hit : bs[j]? = some x := row
        have present := (List.getElem?_eq_some_iff.mp hit).choose
        rw [shift] at eq
        have tail : At bs (i-b.ops.length) j k x :=
          ⟨hit,by omega,bound,stop.imp_right Nat.succ.inj⟩
        rw [locate,ite_eq_right (by rw [size]; omega),ih.mpr ⟨_,tail⟩]
        rfl

theorem existsAt (active : bs ≠ []) (bound : i ≤ (principal bs).length) :
    ∃ j k, locate bs i = some (j,k) := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    simp only [principal,List.flatMap_cons,List.length_append] at bound
    rw [locate]
    split
    · rename_i first
      have le : i ≤ b.ops.length := by
        rcases first with lt|rfl
        · omega
        · simpa using bound
      exact ⟨0,i,ite_eq_left le⟩
    · rename_i next
      obtain ⟨j,k,ok⟩ := ih (not_or.mp next).2 (i := i-b.ops.length) (by unfold principal; omega)
      exact ⟨j+1,k,by rw [ok]; rfl⟩

theorem split (cut : At bs i j k b) :
    (principal bs).take i = principal (bs.take j) ++ b.ops.take k := by
  have drop : bs.drop j = b :: bs.drop (j+1) :=
    List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp cut.row).choose |>.trans
      (by rw [(List.getElem?_eq_some_iff.mp cut.row).choose_spec])
  have eq : principal bs = principal (bs.take j) ++ b.ops ++ principal (bs.drop (j+1)) := by
    conv => lhs; rw [← List.take_append_drop j bs]
    rw [drop]
    simp [principal]
  rw [eq,cut.offset,start,List.append_assoc,List.take_length_add_append,
    List.take_append_of_le_length cut.within]

theorem localBook (cut : At bs i j k b) {s : Ledger.State n}
    (funds : Funded s (principal bs)) :
    book s ((principal bs).take i) = book (book s (principal (bs.take j))) (b.ops.take k) := by
  have enough : Funded s ((principal bs).take i) :=
    (FundingLedger.split.mp (by rw [List.take_append_drop]; exact funds :
      Funded s ((principal bs).take i ++ (principal bs).drop i))).1
  rw [split cut] at enough ⊢
  exact FundingLedger.append enough

end SoraSwap.DlmmLegCut

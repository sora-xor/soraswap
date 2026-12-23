/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeFrames

/-! A well-sized preimage determines the ordinary policy, subject and
all original legs. Only the last step from digest equality to frame
equality requires a binding premise for the particular compared inputs. -/
namespace SoraSwap.PurposeBinding
open StateRoot (Bytes)
open PurposeWire (bounded tuple frame stream)
open PurposeFrames (Instruction Leg Mode valid original purpose transfers transferOk
  transferDomain transcript supplyFields encode fields bindings)

theorem leg {x y : Leg} (a : bounded (fields x) = true) (b : bounded (fields y) = true)
    (same : encode x = encode y) : x = y := by
  have eq := PurposeWire.tuple_same a b rfl same
  cases x
  cases y
  simpa [fields] using eq

theorem sequence {xs ys : List Leg}
    (a : ∀ x ∈ xs, bounded (fields x) = true) (b : ∀ y ∈ ys, bounded (fields y) = true)
    (eq : xs.map encode = ys.map encode) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.map_eq_nil_iff.mp eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨first,rest⟩ := List.cons.inj eq
      rw [leg (a x List.mem_cons_self) (b y List.mem_cons_self) first]
      exact congrArg (y :: ·) (ih (fun l h => a _ (List.mem_cons_of_mem _ h))
        (fun l h => b _ (List.mem_cons_of_mem _ h)) rest)

theorem mode {m n : Mode} (eq : tuple (transcript m) = tuple (transcript n)) : m = n := by
  revert eq
  cases m <;> cases n <;> decide +kernel

theorem six {a b c d e f g h i j k l : Bytes} (same : [a,b,c,d,e,f] = [g,h,i,j,k,l]) :
    b = h ∧ e = k ∧ f = l := by
  simp only [List.cons.injEq] at same
  exact ⟨same.2.1,same.2.2.2.2.1,same.2.2.2.2.2.1⟩

theorem transfer {a b : Bytes} {m n : Mode} {xs ys : List Leg}
    (one : transferOk a m xs = true) (two : transferOk b n ys = true)
    (eq : transferDomain ++ stream (transfers a m xs) =
      transferDomain ++ stream (transfers b n ys)) :
    a = b ∧ m = n ∧ xs = ys := by
  obtain ⟨left,ls,lens⟩ := PurposeFrames.sizes one
  obtain ⟨right,rs,sizes⟩ := PurposeFrames.sizes two
  have lengths : (transfers a m xs).length = (transfers b n ys).length := by simp [transfers]
  have same := PurposeWire.unique lens sizes lengths (List.append_cancel_left eq)
  unfold transfers at same
  obtain ⟨tags,who,last⟩ := six same
  have ordered : bindings xs = bindings ys := @PurposeWire.payload .legs (bindings xs) (bindings ys) last
  exact ⟨@PurposeWire.payload .account a b who,mode (@PurposeWire.payload .tx
      (tuple (transcript m)) (tuple (transcript n)) tags),
    sequence left right (CompactField.same ls rs ordered)⟩

theorem supply {a b x y q r : Bytes} {m n : Bool}
    (one : bounded (supplyFields a m x q) = true)
    (two : bounded (supplyFields b n y r) = true)
    (eq : frame .supply (tuple (supplyFields a m x q)) =
      frame .supply (tuple (supplyFields b n y r))) :
    a = b ∧ m = n ∧ x = y ∧ q = r := by
  have same := PurposeWire.tuple_same one two rfl (PurposeWire.payload eq)
  cases m <;> cases n <;> simp [supplyFields] at same ⊢ <;> exact same

theorem separate (a b : Bytes) : transferDomain ++ a ≠ frame .supply b := by
  intro h
  have eq := congrArg List.head? h
  have leading : transferDomain.head? = some 105 := by decide +kernel
  rw [List.head?_append,leading] at eq
  change some (105 : UInt8) = some 78 at eq
  contradiction

theorem unique {x y : Instruction} (a : valid x = true) (b : valid y = true)
    (eq : original x = original y) : x = y := by
  rcases x with ⟨s,op⟩
  rcases y with ⟨t,act⟩
  cases op <;> cases act
  · obtain ⟨rfl,rfl,rfl⟩ := transfer a b eq
    rfl
  · exact (separate _ _ eq).elim
  · exact (separate _ _ eq.symm).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ :=
      supply (Bool.and_eq_true_iff.mp a).1 (Bool.and_eq_true_iff.mp b).1 eq
    rfl

theorem bound {x y : Instruction} (a : valid x = true) (b : valid y = true)
    (safe : ¬ StateRoot.Conflict [original x] [original y])
    (eq : purpose x = purpose y) : x = y :=
  unique a b (StateRoot.bind safe List.mem_cons_self List.mem_cons_self eq)

end SoraSwap.PurposeBinding

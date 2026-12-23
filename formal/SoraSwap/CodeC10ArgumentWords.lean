/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10WordMemory

/-! Initialize the guest argument table one word at a time. The memory
equations work at arbitrary natural addresses. A checked table additionally
guarantees aligned and in-bounds machine accesses. -/
namespace SoraSwap.CodeC10ArgumentWords
open CodeC10BytePC (Word)
open CodeC10Region (Memory Region table inside contains EqualOn)
open CodeC10WordMemory (applyStore store load bytes window valid)

def write (m : Memory) (a : Nat) (ws : List Word) : Memory :=
  match ws with
  | [] => m
  | w :: tail => write (applyStore m (store a w)) (a+8) tail

def read (m : Memory) (a count : Nat) : List Word :=
  (List.range count).map fun i => load m (a+8*i)

theorem outside (m : Memory) (a : Nat) (ws : List Word) (i : Nat)
    (h : i < a ∨ a+8*ws.length ≤ i) : write m a ws i = m i := by
  induction ws generalizing m a with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons] at h
    rw [write,ih _ _ (by omega)]
    apply CodeC10WordMemory.untouched
    intro hit
    simp [store,window,inside] at hit
    have := of_decide_eq_true hit.1
    have := of_decide_eq_true hit.2
    omega

variable {ws : List Word} {i : Nat} {w : Word}

theorem bytesAt (m : Memory) (a : Nat) (hit : ws[i]? = some w) :
    bytes (write m a ws) (a+8*i) = NoritoChecksum.little 8 w.toNat := by
  induction ws generalizing m a i with
  | nil => simp at hit
  | cons h ws ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      rw [Nat.mul_zero,Nat.add_zero,write,← CodeC10WordMemory.placed m a w]
      apply List.map_congr_left
      intro k mem
      have lt := List.mem_range.mp mem
      rw [outside _ _ _ _ (.inl (by omega))]
    | succ i =>
      rw [write,show a+8*(i+1) = a+8+8*i by omega]
      exact ih _ _ hit

theorem atIndex (m : Memory) (a : Nat) (hit : ws[i]? = some w) :
    load (write m a ws) (a+8*i) = w := by
  rw [load,bytesAt m a hit,NoritoChecksum.roundtrip (by exact w.isLt)]
  simp

theorem roundtrip (m : Memory) (a : Nat) (ws : List Word) :
    read (write m a ws) a ws.length = ws := by
  apply List.ext_getElem
  · simp [read]
  intro i _ hi
  simp only [read,List.getElem_map,List.getElem_range]
  exact atIndex m a (List.getElem?_eq_getElem hi)

theorem byteAt (m : Memory) (a : Nat) (hit : ws[i]? = some w) {j : Nat} (lt : j < 8) :
    (NoritoChecksum.little 8 w.toNat)[j]? = some ⟨write m a ws (a+8*i+j)⟩ := by
  rw [← bytesAt m a hit,CodeC10WordMemory.byteIndex lt]

theorem independent (m n : Memory) (a : Nat) (ws : List Word) (j : Nat)
    (lo : a ≤ j) (hi : j < a+8*ws.length) : write m a ws j = write n a ws j := by
  let k := (j-a)/8
  let b := (j-a)%8
  have lt : k < ws.length := by unfold k; omega
  have rem : b < 8 := Nat.mod_lt _ (by decide)
  have hit := List.getElem?_eq_getElem lt
  have eq := Option.some.inj ((byteAt m a hit rem).symm.trans (byteAt n a hit rem))
  rw [show a+8*k+b = j by unfold k b; omega] at eq
  exact congrArg UInt8.toBitVec eq

theorem checked {a count : Nat} {r : Region} (ok : table a count = some r) (lt : i < count) :
    valid (a+8*i) ∧ contains r (window (a+8*i)) := by
  obtain ⟨start,stop,bound,align,_⟩ := CodeC10Region.extent ok
  simp only [valid,contains,window,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨by omega,decide_eq_true (by omega)⟩,decide_eq_true (by omega),decide_eq_true (by omega)⟩

theorem readAt {m : Memory} {a count : Nat} (ok : read m a count = ws)
    (hit : ws[i]? = some w) : load m (a+8*i) = w := by
  subst ws
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  simpa only [read,List.getElem_map,List.getElem_range] using eq

theorem sameTable {m n : Memory} {a count : Nat} {r : Region}
    (ok : table a count = some r) (eq : EqualOn r m n) : read m a count = read n a count := by
  apply List.map_congr_left
  intro j mem
  have within := (checked ok (List.mem_range.mp mem)).2
  apply CodeC10WordMemory.sameLoad
  intro i hit
  apply eq
  simp only [contains,inside,Bool.and_eq_true] at within hit ⊢
  exact ⟨decide_eq_true (Nat.le_trans (of_decide_eq_true within.1) (of_decide_eq_true hit.1)),
    decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hit.2) (of_decide_eq_true within.2))⟩

end SoraSwap.CodeC10ArgumentWords

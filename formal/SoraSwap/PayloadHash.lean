/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BlakeBlock
import SoraSwap.DetachedSigning

/-!
Unkeyed BLAKE2b with a 32-byte digest, RFC 7693 §3.3. A full last
block is final. Only the empty message ever uses an empty final block.
The Iroha low-bit marker is applied after serialization.
-/
namespace SoraSwap.PayloadHash
open BlakeBlock (State initial compress Step output)
open DetachedSigning.Projection (mark)

def count (n : Nat) := (n-1)/128

def run : Nat → State → Nat → List UInt8 → State
  | 0, s, t, msg => compress s msg (t+msg.length) true
  | n+1, s, t, msg =>
    run n (compress s (msg.take 128) (t+128) false) (t+128) (msg.drop 128)

def digest (msg : List UInt8) := output (run (count msg.length) initial 0 msg)
def signing (msg : List UInt8) := mark (digest msg)

inductive Chain : State → Nat → List UInt8 → State → Prop where
  | last {s z : State} {t : Nat} {bs : List UInt8}
      (short : bs.length ≤ 128) (nonempty : bs ≠ [] ∨ t = 0)
      (bound : t+bs.length < 2^128) (trace : Step s bs (t+bs.length) true z) :
      Chain s t bs z
  | more {s u z : State} {t : Nat} {block rest : List UInt8}
      (full : block.length = 128) (moreBytes : rest ≠ [])
      (bound : t+128 < 2^128) (trace : Step s block (t+128) false u)
      (tail : Chain u (t+128) rest z) : Chain s t (block ++ rest) z

theorem full (n : Nat) : count n * 128 < n ∨ n = 0 := by
  unfold count
  omega

theorem partial_block (n : Nat) : n ≤ (count n + 1) * 128 := by
  unfold count
  omega

theorem sound (n : Nat) (s : State) (t : Nat) (msg : List UInt8)
    (size : count msg.length = n) (empty : msg ≠ [] ∨ t = 0)
    (bound : t+msg.length < 2^128) :
    Chain s t msg (run n s t msg) := by
  induction n generalizing s t msg with
  | zero =>
    have short : msg.length ≤ 128 := by unfold count at size; omega
    exact .last short empty bound ((BlakeBlock.step short ..).mpr rfl)
  | succ n ih =>
    unfold count at size
    have exact_size : (msg.take 128).length = 128 := by rw [List.length_take]; omega
    have after : msg.drop 128 ≠ [] := by
      intro bad
      have h := congrArg List.length bad
      rw [List.length_drop,List.length_nil] at h
      omega
    rw [run]
    have trace := (BlakeBlock.step (Nat.le_of_eq exact_size) s (t+128) false _).mpr rfl
    have tail := ih (compress s (msg.take 128) (t+128) false) (t+128) (msg.drop 128)
      (by unfold count; rw [List.length_drop]; omega) (.inl after)
      (by rw [List.length_drop]; omega)
    have all := Chain.more exact_size after (by omega) trace tail
    rw [List.take_append_drop] at all
    exact all

theorem complete {s z : State} {t : Nat} {msg : List UInt8} (trace : Chain s t msg z) :
    t+msg.length < 2^128 ∧ run (count msg.length) s t msg = z := by
  induction trace with
  | @last s z t bs short _ bound step =>
    have zero : count bs.length = 0 := by unfold count; omega
    rw [zero,run]
    exact ⟨bound,(BlakeBlock.step short ..).mp step⟩
  | @more s u z t block rest len nonempty _ step _ ih =>
    have pos := List.length_pos_iff.mpr nonempty
    have eq : count (block ++ rest).length = (count rest.length).succ := by
      rw [List.length_append,len]
      unfold count
      omega
    rw [eq,run,List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega),List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega),List.nil_append,
      (BlakeBlock.step (Nat.le_of_eq len) ..).mp step,List.length_append]
    exact ⟨by omega,ih.2⟩

def Conforms (msg bytes : List UInt8) :=
  ∃ z, Chain initial 0 msg z ∧ output z = bytes

theorem exact (msg bytes : List UInt8) :
    Conforms msg bytes ↔ msg.length < 2^128 ∧ digest msg = bytes := by
  constructor
  · rintro ⟨z,trace,rfl⟩
    obtain ⟨limit,eq⟩ := complete trace
    exact ⟨by simpa using limit,congrArg output eq⟩
  · rintro ⟨limit,rfl⟩
    exact ⟨_,sound _ _ _ _ rfl (.inr rfl) (by simpa using limit),rfl⟩

theorem digest_length (msg : List UInt8) : (digest msg).length = 32 :=
  BlakeBlock.output_size _

theorem marked (msg : List UInt8) :
    ∃ front b, front.length = 31 ∧ digest msg = front ++ [b] ∧
      signing msg = front ++ [b ||| 1] ∧ (b ||| 1).toNat % 2 = 1 := by
  have h := digest_length msg
  have aux : ∀ xs : List UInt8, xs.length = 32 →
      ∃ front b, front.length = 31 ∧ xs = front ++ [b] ∧
      mark xs = front ++ [b ||| 1] ∧ (b ||| 1).toNat % 2 = 1 := by
    intro xs len
    cases eq : xs.reverse with
    | nil => simp [List.reverse_eq_nil_iff.mp eq] at len
    | cons b bs =>
      have same := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_cons] at same
      rw [same,List.length_append,List.length_singleton] at len
      refine ⟨bs.reverse,b,by omega,same,by rw [mark,eq],?_⟩
      have ones : ∀ i : Fin 256, (i.val.toUInt8 ||| 1).toNat % 2 = 1 := by decide +kernel
      simpa only [UInt8.ofNat_toNat] using ones ⟨b.toNat,b.toNat_lt⟩
  exact aux _ h

theorem signing_length (msg : List UInt8) : (signing msg).length = 32 := by
  obtain ⟨front,b,len,_,eq,_⟩ := marked msg
  rw [eq,List.length_append,len,List.length_singleton]

theorem pair (x y : List UInt8) :
    signing x = signing y ↔ digest x = digest y ∨ DetachedSigning.LastBit (digest x) (digest y) :=
  DetachedSigning.mark_iff

end SoraSwap.PayloadHash

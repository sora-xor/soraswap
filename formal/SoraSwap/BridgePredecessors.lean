/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeGuest

/-! Check every incoming edge of the two comparison sequences. A return
can only restore a continuation saved by a call. Neither a call destination
nor a saved continuation may enter either sequence partway through. -/
namespace SoraSwap.BridgePredecessors
open CodeC10Image (File text raw)
open CodeC10Control (instruction)
open CodeC10Word (Inst decode)
open CodeFlow (State edges)

def interior (j : Nat) := decide (1769 ≤ j ∧ j ≤ 1772 ∨ 1815 ≤ j ∧ j ≤ 1822)

def expected : Nat → Inst
  | 1768 => .immediate 0x30 22 31 160
  | 1769 => .immediate 0x20 10 22 0
  | 1770 => .literal 0x34 11 4
  | 1771 => .syscall 0x1010a
  | 1814 => .immediate 0x20 10 9 0
  | 1815 => .syscall 0xe0
  | 1816 => .immediate 0x20 11 10 0
  | 1817 => .immediate 0x20 10 5 0
  | 1818 => .syscall 0xe0
  | 1819 => .syscall 0x5f
  | 1820 => .immediate 0x20 22 10 0
  | 1821 => .immediate 0x23 17 22 1
  | _ => .halt

def incoming (f : File) (i : Nat) :=
  let op := instruction (text f) i
  match op with
  | .call dst => !interior dst && !interior (i+1)
  | _ => (edges i op).all fun j => !interior j ||
      (j == i+1 && decide (decode (raw f i) = some (expected i)))

def scan (f : File) : Nat → Nat → Bool
  | 0,i => (text f).size ≤ i || incoming f i
  | d+1,i => scan f d i && scan f d (i + (1 <<< d))

def check (f : File) :=
  1822 < (text f).size && (text f).size ≤ 8192 && scan f 13 0

def Pending (s : State) := ∀ i ∈ s.stack, interior i = false

variable {f : File} {i d pos : Nat} {s t : State}

theorem covers (ok : scan f d pos = true) (lo : pos ≤ i)
    (hi : i < pos + (1 <<< d)) (live : i < (text f).size) : incoming f i = true := by
  induction d generalizing pos with
  | zero =>
    have eq : i = pos := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    simpa [scan,Nat.not_le.mpr live] using ok
  | succ d ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : i < pos + (1 <<< d)
    · exact ih left lo side
    · exact ih right (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem predecessor (ok : check f = true) (live : s.pc < (text f).size) (stack : Pending s)
    (edge : CodeC10Flow.Step (text f) s t) :
    Pending t ∧ (interior t.pc = true → t.pc = s.pc+1 ∧
      decode (raw f s.pc) = some (expected s.pc)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have good := covers ok.2 (Nat.zero_le _) (Nat.lt_of_lt_of_le live ok.1.2) live
  cases edge with
  | @ordinary i j saved ordinary goes =>
    refine ⟨stack,fun hit => ?_⟩
    change incoming f i = true at good
    unfold incoming at good
    dsimp only at good
    split at good
    · rename_i dst call
      exact absurd call (ordinary dst)
    · have valid := List.all_eq_true.mp good _ goes
      simpa [show interior j = true from hit] using valid
  | @enter i dst saved call =>
    change incoming f i = true at good
    simp [incoming,call] at good
    refine ⟨?_,fun hit => by rw [show interior dst = true from hit] at good; simp at good⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact good.2
    · exact stack _ old
  | leave _ =>
    exact ⟨fun _ mem => stack _ (List.mem_cons_of_mem _ mem),
      fun hit => absurd hit (by rw [stack _ List.mem_cons_self]; decide)⟩

end SoraSwap.BridgePredecessors

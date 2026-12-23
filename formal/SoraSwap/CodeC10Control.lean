/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Word
import SoraSwap.CodeFlow

/-! Control projection of fully decoded instructions. Every ordinary branch
keeps both successors. A call records its return point. The checked
subset rejects other indirect jumps and nonstandard link registers. -/
namespace SoraSwap.CodeC10Control
open CodeFlow (Inst Text fetch admitted)
open CodeC10Word (decode encode)

def target (pc : Nat) (delta : Int) (make : Nat → Inst) : Inst :=
  let address := (pc : Int) + delta
  if address < 0 then .bad else make address.toNat

def jump (pc link : Nat) (delta : Int) : Inst :=
  if link = 0 then target pc delta .jump
  else if link = 1 then target pc delta .call
  else .bad

def project (pc : Nat) : CodeC10Word.Inst → Inst
  | .branch _ _ _ delta => target pc delta .branch
  | .jal link delta => jump pc link delta
  | .jump link delta => jump pc link.toNat delta
  | .immediate op dst base offset =>
    if op = 0x48 then
      if dst = 0 ∧ base = 1 ∧ offset = 0 then .ret else .bad
    else .next
  | .syscall n => .host n
  | .halt => .halt
  | _ => .next

def control (pc w : Nat) : Inst :=
  match decode w with
  | none => .bad
  | some i => project pc i

def instruction (t : Text) (pc : Nat) := control pc (fetch t pc)

variable {pc w d id : Nat} {k : Int} {i : CodeC10Word.Inst}

theorem offset (make : Nat → Inst) (other : Inst) (valid : other ≠ .bad)
    (hit : target pc k make = other) : ∃ dst : Nat, (pc : Int) + k = dst ∧ make dst = other := by
  simp only [target] at hit
  split at hit
  · exact False.elim (valid hit.symm)
  · exact ⟨((pc : Int) + k).toNat,by omega,hit⟩

theorem decoded (good : admitted (control pc w)) :
    ∃ v, decode w = some v ∧ encode v = w ∧ control pc w = project pc v := by
  cases read : decode w with
  | none => simp [control,read,admitted] at good
  | some v => exact ⟨v,rfl,CodeC10Word.exactWord read,by rw [control,read]⟩

theorem syscalls : control pc w = .host id ↔ decode w = some (.syscall id) := by
  unfold control
  cases read : decode w with
  | none => simp
  | some i =>
    cases i <;> simp only [project,jump,target,Option.some.injEq]
    all_goals repeat' split
    all_goals simp

theorem rawService (h : control pc w = .host id) : w = 0x60000000 + id ∧ id < 16777216 := by
  have read := syscalls.mp h
  have eq := CodeC10Word.exactWord read
  obtain ⟨_,f,_,_,yes⟩ := CodeC10Word.accepted.mp read
  cases f <;> cases yes
  exact ⟨eq.symm,Nat.mod_lt _ (by decide)⟩

theorem ordinaryReturn : control pc w = .ret ↔ decode w = some (.immediate 0x48 0 1 0) := by
  unfold control
  cases read : decode w with
  | none => simp
  | some i =>
    cases i <;> simp only [project,jump,target,Option.some.injEq]
    all_goals repeat' split
    all_goals simp_all

end SoraSwap.CodeC10Control

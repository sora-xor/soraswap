/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeControl

/-! A suffix for each word describes every remaining storage service
through the current procedure's return. Calls concatenate the callee
and continuation. Only a closed failure block may discard the suffix. -/
namespace SoraSwap.BridgeStoragePlan
open CodeFlow (Inst Text State edges)
open CodeC10Control (instruction)
open CodeC10Image (File text)
open BridgeControl (inside cut)

abbrev Site := Nat × Nat

/-- Omit only abort, path construction, TLV equality, authority,
publication, allocation, record codecs, integer equality and quantity GT.
Every other service must occupy a position in the exact schedule. -/
def tracked (id : Nat) :=
  !(id == 0x04 || id == 0x56 || id == 0x5f || id == 0xa4 || id == 0xe0 ||
    id == 0xf0 || id == 0x10035 || id == 0x10036 || id == 0x1010a || id == 0x1014e)

def emit (i : Nat) : Inst → List Site
  | .host id => if tracked id then [(i,id)] else []
  | _ => []

def getAt (i : Nat) : List Site := [(i,0x50)]

def pending (i atWord : Nat) (xs : List Site) :=
  if i ≤ atWord then xs else []

def route := getAt 741 ++ getAt 759
def localAsset := route ++ getAt 3902 ++ getAt 3920
def pause := localAsset ++ getAt 1098
def routeKey := route ++ getAt 3756
def vault := route ++ getAt 4097 ++ getAt 4115
def home := getAt 407 ++ getAt 425 ++ getAt 1160

def main (i : Nat) :=
  pending i 1639 (getAt 652) ++ pending i 1645 route ++ pending i 1654 (getAt 1654) ++
  pending i 1690 pause ++ pending i 1710 (getAt 1710) ++ pending i 1746 routeKey ++
  pending i 1753 localAsset ++ pending i 1760 vault ++ pending i 1767 home ++
  pending i 1778 (getAt 1216) ++ pending i 1782 [(1782,0x1014d)] ++
  pending i 1795 [(1795,0x10144)] ++ pending i 1813 [(1813,0x51)] ++
  pending i 1851 [(1851,0x51)]

def suffix (i : Nat) : List Site :=
  if i < 391 then []
  else if i < 646 then pending i 407 (getAt 407) ++ pending i 425 (getAt 425)
  else if i < 682 then pending i 652 (getAt 652)
  else if i < 725 then pending i 695 localAsset ++ pending i 702 (getAt 1098)
  else if i < 1083 then pending i 741 (getAt 741) ++ pending i 759 (getAt 759)
  else if i < 1138 then pending i 1098 (getAt 1098)
  else if i < 1201 then pending i 1151 (getAt 407 ++ getAt 425) ++ pending i 1160 (getAt 1160)
  else if i < 1616 then pending i 1216 (getAt 1216)
  else if i < 1870 then main i
  else if i < 1880 then main 1671
  else if i < 3734 then main 1727
  else if i < 3880 then pending i 3747 route ++ pending i 3756 (getAt 3756)
  else if i < 4075 then
    pending i 3893 route ++ pending i 3902 (getAt 3902) ++
      (if i ≤ 3920 ∨ 3939 ≤ i ∧ i < 3947 then getAt 3920 else [])
  else pending i 4088 route ++ pending i 4097 (getAt 4097) ++
    (if i ≤ 4115 ∨ 4134 ≤ i ∧ i < 4142 then getAt 4115 else [])

def dead (i : Nat) := decide (83 ≤ i ∧ i < 89)

def localCheck (i : Nat) (op : Inst) :=
  match op with
  | .call d => !dead i && decide (suffix i = suffix d ++ suffix (i+1))
  | .ret => !dead i && decide (suffix i = [])
  | _ => (edges i op).all fun j =>
      cut op i j || dead j || (!dead i && decide (suffix i = emit i op ++ suffix j))

def scan (t : Text) (bits : Nat) : Nat → Nat → Bool
  | 0,i => !inside t bits i || localCheck i (instruction t i)
  | d+1,i => scan t bits d i && scan t bits d (i + (1 <<< d))

def check (f : File) (bits : Nat) :=
  (text f).size ≤ 8192 && scan (text f) bits 13 0

def rest (s : State) := suffix s.pc ++ s.stack.flatMap suffix

variable {t : Text} {bits i j d pos : Nat} {s u : State} {f : File} {op : Inst}

theorem covers (ok : scan t bits d pos = true) (lo : pos ≤ i)
    (hi : i < pos + (1 <<< d)) (here : inside t bits i = true) :
    localCheck i (instruction t i) = true := by
  induction d generalizing pos with
  | zero =>
    have eq : i = pos := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    simpa [scan,here] using ok
  | succ d ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : i < pos + (1 <<< d)
    · exact ih left lo side
    · exact ih right (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem active (ok : check f bits = true) (here : inside (text f) bits i = true) :
    localCheck i (instruction (text f) i) = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have live := of_decide_eq_true (Bool.and_eq_true_iff.mp here).1
  exact covers ok.2 (Nat.zero_le _) (Nat.lt_of_lt_of_le live ok.1) here

theorem ordinary (valid : localCheck i op = true) (direct : ∀ d, op ≠ .call d)
    (edge : j ∈ edges i op) (kept : cut op i j = false) (next : dead j = false) :
    dead i = false ∧ suffix i = emit i op ++ suffix j := by
  unfold localCheck at valid
  split at valid
  · exact absurd rfl (direct _)
  · simp [edges] at edge
  · have h := List.all_eq_true.mp valid _ edge
    simpa [kept,next] using h

theorem follow (ok : check f bits = true) (here : inside (text f) bits s.pc = true)
    (edge : CodeC10Flow.Step (text f) s u)
    (kept : cut (instruction (text f) s.pc) s.pc u.pc = false) (next : dead u.pc = false) :
    dead s.pc = false ∧ rest s = emit s.pc (instruction (text f) s.pc) ++ rest u := by
  have valid := active ok here
  cases edge with
  | ordinary direct goes =>
    obtain ⟨alive,seq⟩ := ordinary valid direct goes kept next
    exact ⟨alive,by simp only [rest,seq,List.append_assoc]⟩
  | enter call =>
    simp only [call,localCheck,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
    exact ⟨valid.1,by simp [rest,call,emit,valid.2]⟩
  | leave ret =>
    simp only [ret,localCheck,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
    exact ⟨valid.1,by simp [rest,ret,emit,valid.2]⟩

theorem returned (ok : check f bits = true) (here : inside (text f) bits s.pc = true)
    (ret : instruction (text f) s.pc = .ret) (outer : s.stack = []) :
    dead s.pc = false ∧ rest s = [] := by
  have valid := active ok here
  rw [ret] at valid
  simpa [localCheck,rest,outer] using valid

end SoraSwap.BridgeStoragePlan

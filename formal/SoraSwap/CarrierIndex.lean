/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallPayload

namespace SoraSwap.CarrierIndex
open SigningFiles (Bytes)

structure State where
  tip : Nat
  lookup : Bytes → Option Nat

def empty : State := ⟨0,fun _ => none⟩

def Sound (s : State) : Prop :=
  ∀ key h, s.lookup key = some h → 0 < h ∧ h ≤ s.tip

/-- Projection of the signed transaction checks on an ordinary block. -/
def validate (s : State) (height : Nat) (ids : List Bytes) :=
  ids.all (fun key => !(s.lookup key).any (fun h => decide (h < height))) &&
    decide ids.Nodup

def record (s : State) (ids : List Bytes) : State :=
  ⟨s.tip+1,fun key => if key ∈ ids then some (s.tip+1) else s.lookup key⟩

/-- Restrict publication to a direct extension of the retained parent. -/
def publish (s : State) (parent : Nat) (ids : List Bytes) : Option State :=
  if s.tip = parent ∧ validate s (parent+1) ids then some (record s ids) else none

variable {s t u : State} {parent height h : Nat} {key : Bytes} {ids : List Bytes}

theorem genesis : Sound empty := by
  simp [Sound,empty]

theorem valid : validate s height ids = true ↔
    (∀ k ∈ ids, ∀ i, s.lookup k = some i → height ≤ i) ∧ ids.Nodup := by
  simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  cases s.lookup k <;> simp

theorem accepted : publish s parent ids = some t ↔
    s.tip = parent ∧ validate s (parent+1) ids = true ∧ t = record s ids := by
  unfold publish
  split
  · rename_i pass
    simp [pass,eq_comm]
  · rename_i fail
    simp only [reduceCtorEq,false_iff]
    exact fun h => fail ⟨h.1,h.2.1⟩

theorem fresh (sound : Sound s) : publish s parent ids = some t ↔
    s.tip = parent ∧ (∀ k ∈ ids, s.lookup k = none) ∧ ids.Nodup ∧ t = record s ids := by
  rw [accepted,valid]
  constructor
  · rintro ⟨rfl,⟨prior,distinct⟩,rfl⟩
    refine ⟨rfl,?_,distinct,rfl⟩
    intro k member
    cases eq : s.lookup k with
    | none => rfl
    | some i => exact False.elim (Nat.not_lt.mpr (sound k i eq).2 (prior k member i eq))
  · rintro ⟨parentEq,unused,distinct,eq⟩
    refine ⟨parentEq,⟨?_,distinct⟩,eq⟩
    intro k member i hit
    rw [unused k member] at hit
    contradiction

theorem progress (ok : publish s parent ids = some t) :
    s.tip = parent ∧ t.tip = s.tip + 1 ∧ ids.Nodup := by
  obtain ⟨eq,pass,rfl⟩ := accepted.mp ok
  exact ⟨eq,rfl,(valid.mp pass).2⟩

theorem recorded (ok : publish s parent ids = some t) (k : Bytes) :
    t.lookup k = if k ∈ ids then some t.tip else s.lookup k := by
  rw [(accepted.mp ok).2.2]
  rfl

theorem preserved (sound : Sound s) (ok : publish s parent ids = some t) : Sound t := by
  intro k i hit
  rw [recorded ok] at hit
  have step := (progress ok).2.1
  split at hit
  · cases hit
    omega
  · exact ⟨(sound k i hit).1,Nat.le_trans (sound k i hit).2 (by omega)⟩

theorem refuse (held : s.lookup key = some h) (past : h ≤ s.tip)
    (member : key ∈ ids) : publish s parent ids = none := by
  cases eq : publish s parent ids with
  | none => rfl
  | some t =>
    obtain ⟨rfl,pass,_⟩ := accepted.mp eq
    exact False.elim (Nat.not_lt.mpr past ((valid.mp pass).1 key member h held))

theorem stable (sound : Sound s) (ok : publish s parent ids = some t)
    (held : s.lookup key = some h) : t.lookup key = some h := by
  rw [recorded ok]
  split
  · rename_i hit
    rw [refuse held (sound _ _ held).2 hit] at ok
    contradiction
  · exact held

end SoraSwap.CarrierIndex

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorPolicy
import SoraSwap.FeeLimits

/-! Quantities use 10⁻²⁸ units. Each nonzero component is checked
against the same program's global vault. Budget selection uses the
revision. Vault balances and window keys do not include it. -/
namespace SoraSwap.SponsorCapacity

open SigningFiles (Bytes)
open SponsorPolicy (Request Policy)
open ManifestFees (Charge total)
open FeeDecimal (fits Fits)

structure Budget where
  period : Nat
  transaction : Nat
  block : Nat
  program : Nat
  user : Nat
  reserve : Nat
  deriving DecidableEq

inductive Window where
  | block (height : Nat)
  | program (epoch : Nat)
  | user (epoch : Nat) (beneficiary : Bytes)
  deriving DecidableEq

structure Cell where
  vault : Nat
  spent : Window → Nat

abbrev Book := Bytes → Bytes → Cell

structure Terms where
  globalAsset : Bytes → Bool
  lookup : Bytes → Nat → Bytes → Option Budget

def epoch (q : Request) (b : Budget) := (q.height - 1) / b.period

def keys (q : Request) (b : Budget) : List Window :=
  [.block q.height,.program (epoch q b),.user (epoch q b) q.user]

def windows (q : Request) (b : Budget) : List (Window × Nat) :=
  [(.block q.height,b.block),(.program (epoch q b),b.program),(.user (epoch q b) q.user,b.user)]

def room (q : Request) (b : Budget) (c : Cell) (v : Nat) :=
  decide (0 < b.period ∧ v ≤ b.transaction) && fits v &&
    ((windows q b).all fun (w,k) => fits (c.spent w + v) && decide (c.spent w + v ≤ k)) &&
    fits (v + b.reserve) && decide (v + b.reserve ≤ c.vault)

def check (t : Terms) (q : Request) (s : Book) (a : Bytes) (v : Nat) :=
  t.globalAsset a && (t.lookup q.program q.revision a).any fun b =>
    room q b (s q.program a) v

def Capacity (q : Request) (b : Budget) (c : Cell) (v : Nat) :=
  0 < b.period ∧ v ≤ b.transaction ∧ Fits v ∧
  (∀ w k, (w,k) ∈ windows q b → Fits (c.spent w + v) ∧ c.spent w + v ≤ k) ∧
  Fits (v + b.reserve) ∧ v + b.reserve ≤ c.vault

variable {q : Request} {b : Budget} {s : Book} {t : Terms} {c : Cell} {a : Bytes} {v : Nat}

theorem membership (q : Request) (b : Budget) (w : Window) :
    w ∈ keys q b ↔ ∃ k, (w,k) ∈ windows q b := by
  simp [keys,windows]; grind

theorem distinct (q : Request) (b : Budget) : (keys q b).Nodup := by
  simp [keys]

theorem exact : room q b c v = true ↔ Capacity q b c v := by
  simp [room,Capacity,List.all_eq_true,FeeDecimal.fits_iff,and_assoc]

theorem approved : check t q s a v = true ↔
    t.globalAsset a ∧ ∃ b, t.lookup q.program q.revision a = some b ∧
      Capacity q b (s q.program a) v := by
  simp [check,Option.any_eq_true,exact]

def remaining (limit spent : Nat) :=
  if spent ≤ limit ∧ fits (limit - spent) then limit - spent else 0

open scoped Classical in
theorem remaining_eq {limit spent : Nat} :
    remaining limit spent = if Fits (limit - spent) then limit - spent else 0 := by
  unfold remaining
  by_cases h : spent ≤ limit
  · simp [h,FeeDecimal.fits_iff]
  · simp [h,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]

def increment (q : Request) (b : Budget) (c : Cell) (v : Nat) : Cell :=
  ⟨c.vault - v,fun w => if w ∈ keys q b then c.spent w + v else c.spent w⟩

def write (q : Request) (s : Book) (a : Bytes) (b : Budget) (v : Nat) : Book :=
  fun p id => if p = q.program ∧ id = a then increment q b (s p id) v else s p id

def debit (t : Terms) (q : Request) (s : Book) (x : Charge) : Option Book := do
  let b ← t.lookup q.program q.revision x.asset
  if check t q s x.asset x.amount && fits ((s q.program x.asset).vault - x.amount) then
    return write q s x.asset b x.amount
  else none

structure Applied (t : Terms) (q : Request) (s : Book) (x : Charge) (u : Book) (b : Budget) :
    Prop where
  globalAsset : t.globalAsset x.asset
  budget : t.lookup q.program q.revision x.asset = some b
  capacity : Capacity q b (s q.program x.asset) x.amount
  reduced : Fits ((s q.program x.asset).vault - x.amount)
  changed : u = write q s x.asset b x.amount

variable {x : Charge} {u : Book}

theorem charged : debit t q s x = some u ↔ ∃ b, Applied t q s x u b := by
  unfold debit
  constructor
  · intro h
    obtain ⟨b,found,rest⟩ := Option.bind_eq_some_iff.mp h
    simp [approved,found,FeeDecimal.fits_iff] at rest
    exact ⟨b,rest.1.1.1,found,rest.1.1.2,rest.1.2,rest.2.symm⟩
  · rintro ⟨b,h⟩
    simp [h.budget,approved,h.globalAsset,h.capacity,FeeDecimal.fits_iff,h.reduced,h.changed]

theorem effect (ok : Applied t q s x u b) :
    let before := s q.program x.asset
    let after := u q.program x.asset
    after.vault + x.amount = before.vault ∧ b.reserve ≤ after.vault ∧
    x.amount ≤ b.transaction ∧
    (∀ w k, (w,k) ∈ windows q b → after.spent w = before.spent w + x.amount ∧
      after.spent w ≤ k ∧ Fits (after.spent w)) ∧
    ∀ w, w ∉ keys q b → after.spent w = before.spent w := by
  obtain ⟨_,_,⟨_,limit,_,bounded,_,vault⟩,_,rfl⟩ := ok
  simp only [write,increment,and_self,ite_true]
  refine ⟨by omega,by omega,limit,?_,?_⟩
  · intro w k h
    rw [ite_eq_left ((membership q b w).mpr ⟨k,h⟩)]
    exact ⟨rfl,(bounded w k h).2,(bounded w k h).1⟩
  · intro w h
    simp [h]

theorem locality (ok : debit t q s x = some u) (p id : Bytes)
    (other : p ≠ q.program ∨ id ≠ x.asset) : u p id = s p id := by
  obtain ⟨b,h⟩ := charged.mp ok
  rw [h.changed,write]
  split <;> grind

end SoraSwap.SponsorCapacity

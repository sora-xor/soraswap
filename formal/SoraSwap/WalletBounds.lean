/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyBook

/-!
Two assets observed at the boundary of each atomic invocation. A single
request moving both is counted once. No credit can hide a debit from a
different invocation. No debit is attributed to an intermediate state
of a transaction that rolled back.
-/
namespace SoraSwap.WalletBounds
open Ledger (State Asset)
open MultiSigner (Step Call ledger)
open BodyBook (Body label book paid)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {s : State n} {w : Fin n} {assets : Bool → Asset}
  {xs : List (Step p n)} {ls : List Body} {cap floor : Body → Nat} {side : Bool}

def debit (s t : State n) (w : Fin n) (a : Asset) := s.balance a w - t.balance a w
def credit (s t : State n) (w : Fin n) (a : Asset) := t.balance a w - s.balance a w

def total (value : State n → State n → Nat) (s : State n) : List (Step p n) → Nat
  | [] => 0
  | .observe _ :: tail => total value s tail
  | .invoke x :: tail => value s (paid s x) + total value (paid s x) tail

def spent (s : State n) (w : Fin n) (a : Asset) := total (p := p) (fun u v => debit u v w a) s
def received (s : State n) (w : Fin n) (a : Asset) := total (p := p) (fun u v => credit u v w a) s

def Loss (s t : State n) (w : Fin n) (assets : Bool → Asset) :=
  ∃ side, t.balance (assets side) w < s.balance (assets side) w

instance (s t : State n) (w : Fin n) (assets : Bool → Asset) : Decidable (Loss s t w assets) := by
  unfold Loss
  infer_instance

def charges (s : State n) (w : Fin n) (assets : Bool → Asset) : List (Step p n) → List Body
  | [] => []
  | .observe _ :: tail => charges s w assets tail
  | .invoke x :: tail =>
    let t := paid s x
    let later := charges t w assets tail
    if Loss s t w assets then (label x).toList ++ later else later

def Covers (s : State n) (w : Fin n) (assets : Bool → Asset) (side : Bool)
    (xs : List (Step p n)) (ls : List Body) (cap floor : Body → Nat) : Prop :=
  ∀ l x r, xs = l ++ .invoke x :: r →
    let u := ledger s l
    let v := paid u x
    Loss u v w assets → ∃ b, label x = some b ∧ b ∈ ls ∧
      debit u v w (assets side) ≤ cap b ∧ floor b ≤ credit u v w (assets side)

theorem accounting (s : State n) (w : Fin n) (a : Asset) (xs : List (Step p n)) :
    (ledger s xs).balance a w + spent s w a xs = s.balance a w + received s w a xs := by
  unfold spent received
  induction xs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | observe e => exact ih s
    | invoke x =>
      change (ledger (paid s x) rest).balance a w + _ = _
      have later := ih (paid s x)
      simp only [total,debit,credit] at later ⊢
      omega

theorem both (all : Covers s w assets side xs ls cap floor) :
    spent s w (assets side) xs ≤ ((charges s w assets xs).map cap).sum ∧
    ((charges s w assets xs).map floor).sum ≤ received s w (assets side) xs ∧
    ∀ b ∈ charges s w assets xs, b ∈ ls := by
  unfold spent received
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ mem => by contradiction⟩
  | cons e rest ih =>
    cases e with
    | observe event =>
      apply ih
      intro l x r split u v loss
      exact all (.observe event :: l) x r (by rw [split]; rfl) loss
    | invoke x =>
      have tail : Covers (paid s x) w assets side rest ls cap floor := by
        intro l y r split u v loss
        exact all (.invoke x :: l) y r (by rw [split]; rfl) loss
      obtain ⟨less,more,seen⟩ := ih tail
      simp only [total,charges]
      by_cases loss : Loss s (paid s x) w assets
      · obtain ⟨b,tag,mem,cost,earned⟩ := all [] x rest rfl loss
        simp only [ite_eq_left loss,tag,Option.toList_some,List.cons_append,List.nil_append,
          List.map_cons,List.sum_cons]
        exact ⟨Nat.add_le_add cost less,Nat.add_le_add earned more,
          fun y h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ mem) (seen y)⟩
      have zero : debit s (paid s x) w (assets side) = 0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (fun h => loss ⟨side,h⟩))
      simp only [ite_eq_right loss,zero,Nat.zero_add]
      exact ⟨less,Nat.le_trans more (Nat.le_add_left _ _),seen⟩

theorem bounded (all : Covers s w assets side xs ls cap floor)
    (once : (charges s w assets xs).Nodup) :
    spent s w (assets side) xs ≤ (ls.map cap).sum ∧
    ((charges s w assets xs).map floor).sum ≤ received s w (assets side) xs ∧
    s.balance (assets side) w + ((charges s w assets xs).map floor).sum ≤
      (ledger s xs).balance (assets side) w + (ls.map cap).sum := by
  obtain ⟨less,more,seen⟩ := both all
  have small := Nat.le_trans less (BodyBook.bounded _ _ cap once seen)
  have eq := accounting s w (assets side) xs
  exact ⟨small,more,by omega⟩

/-- Locate a specific charge in the input, keeping its earlier observations. -/
theorem witness {b : Body} (mem : b ∈ charges s w assets xs) :
    ∃ l x r, xs = l ++ .invoke x :: r ∧ label x = some b ∧
      Loss (ledger s l) (paid (ledger s l) x) w assets := by
  induction xs generalizing s with
  | nil => contradiction
  | cons e rest ih =>
    cases e with
    | observe event =>
      obtain ⟨l,x,r,split,tag,loss⟩ := ih mem
      exact ⟨.observe event :: l,x,r,by rw [split]; rfl,tag,loss⟩
    | invoke x =>
      rw [charges] at mem
      by_cases head : label x = some b ∧ Loss s (paid s x) w assets
      · exact ⟨[],x,rest,rfl,head⟩
      have later : b ∈ charges (paid s x) w assets rest := by
        split at mem
        · exact (List.mem_append.mp mem).resolve_left (fun m => head ⟨by simpa using m,by assumption⟩)
        exact mem
      obtain ⟨l,y,r,split,tag,loss⟩ := ih later
      exact ⟨.invoke x :: l,y,r,by rw [split]; rfl,tag,loss⟩

/-- The two charged occurrences are distinct even when the calls, signatures
    and all the wallet amounts are identical. The second sees the first. -/
def Replayed (s : State n) (w : Fin n) (assets : Bool → Asset) (xs : List (Step p n)) : Prop :=
  ∃ l x m y r b, xs = l ++ .invoke x :: (m ++ .invoke y :: r) ∧
    label x = some b ∧ label y = some b ∧
    Loss (ledger s l) (paid (ledger s l) x) w assets ∧
    Loss (ledger s (l ++ .invoke x :: m)) (paid (ledger s (l ++ .invoke x :: m)) y) w assets

theorem repeated (twice : ¬(charges s w assets xs).Nodup) :
    Replayed s w assets xs := by
  induction xs generalizing s with
  | nil => simp [charges] at twice
  | cons e rest ih =>
    cases e with
    | observe event =>
      obtain ⟨l,x,m,y,r,b,split,tag,next,loss,again⟩ := ih twice
      exact ⟨.observe event :: l,x,m,y,r,b,by rw [split]; rfl,tag,next,loss,again⟩
    | invoke x =>
      by_cases tail : (charges (paid s x) w assets rest).Nodup
      · rw [charges] at twice
        split at twice
        · rename_i now
          cases tag : label x with
          | none => simp [tag,tail] at twice
          | some b =>
            simp only [tag,Option.toList_some,List.cons_append,List.nil_append,
              List.nodup_cons,tail,and_true,Decidable.not_not] at twice
            obtain ⟨l,y,r,split,next,again⟩ := witness twice
            exact ⟨[],x,l,y,r,b,by rw [split]; rfl,tag,next,now,again⟩
        contradiction
      obtain ⟨l,y,m,z,r,b,split,tag,next,loss,again⟩ := ih tail
      exact ⟨.invoke x :: l,y,m,z,r,b,by rw [split]; rfl,tag,next,loss,again⟩

end SoraSwap.WalletBounds

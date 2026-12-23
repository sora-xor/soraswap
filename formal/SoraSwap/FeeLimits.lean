/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestFees

/-! Reconcile the two separately checked singleton charges with the
canonical signed list. A zero charge needs no limit. A second invocation
for the same kind would require a separate argument. -/
namespace SoraSwap.FeeLimits

open ManifestFees (Kind Charge Canonical Within total)
open SigningFiles (Bytes)

structure Bill where
  gasAsset : Bytes
  gasAmount : Nat
  nexusAsset : Bytes
  nexusAmount : Nat
  deriving DecidableEq

def find (ls : List Charge) (k : Kind) :=
  ls.find? fun l => decide (l.kind = k)

def covers (ls : List Charge) (c : Charge) :=
  (find ls c.kind).any fun l => l.asset == c.asset && decide (c.amount ≤ l.amount)

def row (k : Kind) (a : Bytes) (n : Nat) : List Charge :=
  if n = 0 then [] else [⟨k,a,n⟩]

def charges (b : Bill) :=
  row .pipelineGas b.gasAsset b.gasAmount ++ row .nexus b.nexusAsset b.nexusAmount

def allowed (ls : List Charge) (b : Bill) := (charges b).all (covers ls)

def actual (b : Bill) : Kind → Nat
  | .pipelineGas => b.gasAmount
  | .nexus => b.nexusAmount

def padded (ls : List Charge) (b : Bill) :=
  ls.map fun l => {l with amount := actual b l.kind}

def part (a asset : Bytes) (v : Nat) := if a = asset then v else 0

variable {ls : List Charge} {b : Bill}

theorem check (ls : List Charge) (k : Kind) (a : Bytes) (n : Nat) :
    (row k a n).all (covers ls) = true ↔
      n = 0 ∨ ∃ l, find ls k = some l ∧ l.asset = a ∧ n ≤ l.amount := by
  unfold row
  cases f : find ls k <;> split <;> simp_all [covers]

theorem both :
    allowed ls b = true ↔
    (b.gasAmount = 0 ∨ ∃ l, find ls .pipelineGas = some l ∧
      l.asset = b.gasAsset ∧ b.gasAmount ≤ l.amount) ∧
    (b.nexusAmount = 0 ∨ ∃ l, find ls .nexus = some l ∧
      l.asset = b.nexusAsset ∧ b.nexusAmount ≤ l.amount) := by
  simp only [allowed,charges,List.all_append,Bool.and_eq_true,check]

theorem gross (b : Bill) (a : Bytes) : total a (charges b) =
    part b.gasAsset a b.gasAmount + part b.nexusAsset a b.nexusAmount := by
  unfold charges row
  split <;> split <;> simp_all [total,part] <;> grind

theorem parts {q v : Nat} (a asset id : Bytes) (ok : q = 0 ∨ id = asset ∧ q ≤ v) :
    q ≤ v ∧ part id a q = part asset a q := by
  rcases ok with rfl | ⟨rfl,h⟩ <;> simp_all [part]

theorem reconcile (canonical : Canonical ls) (ok : allowed ls b = true) (a : Bytes) :
    Within (padded ls b) ls ∧ total a (padded ls b) = total a (charges b) := by
  rw [gross]
  rw [both] at ok
  rcases ManifestFees.shape canonical with rfl | ⟨⟨k,id,v⟩,rfl⟩ |
    ⟨⟨k,p,x⟩,⟨j,t,y⟩,rfl,h,g⟩
  · simp [find] at ok
    exact ⟨.nil,by simp [padded,total,ok,part]⟩
  · cases k <;> simp [find,List.find?] at ok
    · obtain ⟨le,eq⟩ := parts a _ _ ok.2
      exact ⟨.cons le .nil,by simp [padded,actual,total,part,ok.1] at eq ⊢; exact eq⟩
    · obtain ⟨le,eq⟩ := parts a _ _ ok.1
      exact ⟨.cons le .nil,by simp [padded,actual,total,part,ok.2] at eq ⊢; exact eq⟩
  · dsimp at h g
    subst k j
    simp [find,List.find?] at ok
    obtain ⟨lh,eh⟩ := parts a _ _ ok.1
    obtain ⟨lg,eg⟩ := parts a _ _ ok.2
    exact ⟨.cons lg (.cons lh .nil),by
      simp [padded,total,actual,part] at eh eg ⊢
      rw [eh,eg,Nat.add_comm]⟩

theorem bounded (canonical : Canonical ls) (ok : allowed ls b = true) (a : Bytes) :
    total a (charges b) ≤ total a ls := by
  obtain ⟨smaller,eq⟩ := reconcile canonical ok a
  rw [← eq]
  exact ManifestFees.total_le _ smaller

end SoraSwap.FeeLimits

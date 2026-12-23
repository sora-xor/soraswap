/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorHealth

/-! Evaluate the staged key/value pairs against one pre-call snapshot.
The column types correspond to the maps in the image. The two cash
counters are auxiliary accounting fields and have no storage slots. -/
namespace SoraSwap.CodeOperatorStorage
open CodeOperatorSelect (Frame recorded)
open CodeOperatorMachine (Cell)
open CodeOperatorDecode (Edit changes)
open CodeOperatorExecution (Proposal Change maximum write reading)
open OperatorExecution (Service Flow)

variable {n : Nat}

structure Store (n : Nat) where
  owner : Option (Fin n)
  bond : Option Ledger.Asset
  bondVault : Option (Fin n)
  fee : Option Ledger.Asset
  feeVault : Option (Fin n)
  minimum : Option Nat
  bonded : Option Nat
  health : Option Int
  last : Option Int
  fees : Option Nat
  jailed : Option Int
  pending : Option Nat
  due : Option Int
  delay : Option Int
  deriving DecidableEq, Repr

def snapshot (delay : Option Nat) (health : Int) : Option (Service n) → Store n
  | none => ⟨none,none,none,none,none,none,none,none,none,none,none,none,none,delay.map Int.ofNat⟩
  | some r =>
    let t := r.terms
    let u := r.funds
    ⟨some t.owner,some t.bond,some t.bondVault,some t.fee,some t.feeVault,some t.minimum,
      some u.bonded,some health,some r.last,some u.fees,some u.jailed.toNat,
      if recorded r then some u.pending else none,
      if recorded r then some u.due else none,delay.map Int.ofNat⟩

def set (f : Frame n) (old s : Store n) : Cell × Cell → Option (Store n)
  | (.key 12 _,.encoded 7 .owner) => some {s with owner := some f.terms.owner}
  | (.key 13 _,.encoded 5 .bondAsset) => some {s with bond := some f.terms.bond}
  | (.key 14 _,.encoded 7 .bondVault) => some {s with bondVault := some f.terms.bondVault}
  | (.key 4 _,.encoded 5 .feeAsset) => some {s with fee := some f.terms.fee}
  | (.key 6 _,.encoded 7 .feeVault) => some {s with feeVault := some f.terms.feeVault}
  | (.key 16 _,.encoded 10 .minimum) => some {s with minimum := some f.terms.minimum}
  | (.key 15 _,.encoded 10 (.lit 1)) => some {s with bonded := some 0}
  | (.key 15 _,.encoded 10 (.addQ (.field (.key 15 _)) .qty)) => do
    return {s with bonded := some ((← old.bonded) + f.qty)}
  | (.key 15 _,.encoded 10 (.subQ (.field (.key 15 _)) .qty)) => do
    let held ← old.bonded
    guard (f.qty ≤ held)
    return {s with bonded := some (held - f.qty)}
  | (.key 20 _,.encoded 21 (.lit 26)) => some {s with health := some maximum}
  | (.key 20 _,.encoded 21 .health) => some {s with health := some f.health}
  | (.key 25 _,.encoded 19 (.lit 18)) => some {s with last := some 0}
  | (.key 25 _,.encoded 19 .slot) => some {s with last := some f.slot}
  | (.key 9 _,.encoded 10 (.lit 1)) => some {s with fees := some 0}
  | (.key 9 _,.encoded 10 (.addQ (.field (.key 9 _)) .qty)) => do
    return {s with fees := some ((← old.fees) + f.qty)}
  | (.key 17 _,.encoded 19 (.lit 24)) => some {s with jailed := some 1}
  | (.key 17 _,.encoded 19 (.lit 18)) => some {s with jailed := some 0}
  | (.key 29 _,.encoded 10 (.lit 1)) => some {s with pending := some 0}
  | (.key 29 _,.encoded 10 (.addQ (.lit 1) .qty)) => some {s with pending := some f.qty}
  | (.key 29 _,.encoded 10 (.addQ (.field (.key 29 _)) .qty)) => do
    return {s with pending := some ((← old.pending) + f.qty)}
  | (.key 31 _,.encoded 19 (.addI .now (.lit 37))) => some {s with due := some (f.now + 7200)}
  | (.key 31 _,.encoded 19 (.addI .now (.field (.key 34 _)))) => do
    return {s with due := some (f.now + (← old.delay))}
  | (.key 34 (.lit 33),.encoded 19 .delay) => some {s with delay := some f.slot}
  | _ => none

def store (f : Frame n) (h : Nat) (pairs : List (Cell × Cell)) :=
  let old := snapshot f.delay h f.row
  pairs.foldlM (set f old) old

def after (f : Frame n) (h : Nat) (c : Change n) (health : Option Int) :=
  let score := health.getD h
  match c with
  | .register r | .act r _ => snapshot f.delay score (some r)
  | .delay slots => snapshot (some slots) score f.row

def Canonical (r : Service n) := 0 < r.funds.pending → 0 < r.funds.due

def Fits (f : Frame n) : Edit → Prop
  | .register => f.row = none
  | .delay => 0 ≤ f.slot
  | .withdraw => ∀ r, f.row = some r → 0 < r.funds.pending
  | .request prior configured _ => ∀ r, f.row = some r →
      0 < f.qty ∧ f.qty ≤ r.funds.bonded ∧ prior = recorded r ∧ configured = f.delay.isSome
  | .heartbeat _ => 0 ≤ f.slot
  | _ => True

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {f : Frame n} {e : Edit} {c : Change n} {flow : Flow n}

theorem evaluated (h : Nat) (valid : ∀ r, f.row = some r → Canonical r)
    (guarded : Fits f e) (result : write f flow e = some c) :
    store f h (changes e) = some (after f h c (reading f e)) := by
  cases e with
  | register =>
    cases result
    rw [store,after,show f.row = none from guarded]
    rfl
  | delay =>
    cases result
    have eq := Int.toNat_of_nonneg (show 0 ≤ f.slot from guarded)
    cases row : f.row <;> simp [store,row,changes,after,snapshot,reading,eq] <;> rfl
  | request prior configured jail =>
    cases row : f.row with
    | none => simp [write,row] at result
    | some r =>
      obtain ⟨pos,bound,rfl,rfl⟩ := guarded r row
      cases p : recorded r <;> cases d : f.delay <;> cases jail <;>
        simp [write,row,p,d] at result <;> subst c <;>
        simp only [store,after,reading,row,snapshot,p,d] <;>
        simp [changes,CodeOperatorDecode.pair,CodeOperatorSpec.value,CodeOperatorSpec.key,
          set,bound,pos,guard,recorded] <;> first | rfl | omega
  | withdraw =>
    cases row : f.row with
    | none => simp [write,row] at result
    | some r =>
      have due := valid r row (guarded r row)
      simp [write,row] at result
      subst c
      simp [store,changes,after,reading,row,snapshot,recorded,due] <;> rfl
  | heartbeat jailed =>
    cases row : f.row with
    | none => simp [write,row] at result
    | some r =>
      simp [write,row] at result
      subst c
      cases jailed <;>
        simp [store,changes,after,reading,row,snapshot,Int.toNat_of_nonneg guarded] <;> rfl
  | bond clear =>
    cases row : f.row with
    | none => simp [write,row] at result
    | some r =>
      simp [write,row] at result
      subst c
      cases clear <;> simp [store,changes,after,reading,row,snapshot] <;> rfl
  | accrue | claim =>
    cases row : f.row with
    | none => simp [write,row] at result
    | some r =>
      simp [write,row] at result
      subst c
      rw [store,after,row]
      rfl

end SoraSwap.CodeOperatorStorage

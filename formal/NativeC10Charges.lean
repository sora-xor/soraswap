/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Release

/-!
Compute gross auxiliary debits directly from the committed events and
the checked principal journal. The checks do not require the observer to
supply a segmentation. Provenance comes from the handler execution.
-/
namespace SoraSwap.NativeC10Charges
open Iroha (AssetKey LedgerEvent replay touchedKeys)
open Native (total debit)
open NativeWallet (paid received volume)
open NativePosting (full auxiliary cost)
open NativeC10Settlement (Settlement tagged)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativeDirect (Row segments)
open NativeEffects (trace)

def extra (l : Iroha.Ledger) (expected log : List LedgerEvent) (k : AssetKey) :=
  total debit k l log - volume (paid k) expected

def within (l : Iroha.Ledger) (expected log : List LedgerEvent) (limit : AssetKey → Nat) : Bool :=
  match replay log l with
  | .error _ => false
  | .ok _ => (touchedKeys log).all fun k =>
    let principal := volume (paid k) expected
    let actual := total debit k l log
    decide (principal ≤ actual ∧ actual ≤ principal + limit k)

variable {n : Nat} {m : Layout n} {w v : Store} {t : Ledger.State n}
  {os : List (Ledger.Op n)} {rs : List Row} {log : List LedgerEvent} {limit : AssetKey → Nat}

theorem gross (h : Settlement m w v t os rs) (posted : log = trace (segments rs)) (k : AssetKey) :
    total debit k w.numeric.ledger log =
      volume (paid k) (os.map m.event) + auxiliary debit k w.numeric.ledger (tagged rs) := by
  have eq := h.ledger.debits k
  rw [h.ordered] at eq
  rw [posted,← NativePosting.full_mark]
  exact eq

theorem amount (h : Settlement m w v t os rs) (posted : log = trace (segments rs)) (k : AssetKey) :
    extra w.numeric.ledger (os.map m.event) log k =
      auxiliary debit k w.numeric.ledger (tagged rs) := by
  rw [extra,gross h posted]
  omega

theorem checked (h : Settlement m w v t os rs) (posted : log = trace (segments rs)) :
    within w.numeric.ledger (os.map m.event) log limit = true ↔
      ∀ k, auxiliary debit k w.numeric.ledger (tagged rs) ≤ limit k := by
  have eq : full (tagged rs) = log := by rw [posted,tagged,NativePosting.full_mark]
  have ok := h.ledger.replayed
  rw [eq] at ok
  simp only [within,ok,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro bound k
    by_cases seen : k ∈ touchedKeys log
    · have le := (bound k seen).2
      rw [gross h posted] at le
      omega
    · rw [NativeEffectCheck.absent _ _ _ (by rw [eq]; exact seen)]
      exact Nat.zero_le _
  · intro safe k _
    rw [gross h posted]
    have le := safe k
    omega

theorem refused (h : Settlement m w v t os rs) (posted : log = trace (segments rs)) :
    within w.numeric.ledger (os.map m.event) log limit = false ↔
      ∃ k ∈ touchedKeys log, limit k < extra w.numeric.ledger (os.map m.event) log k := by
  have eq : full (tagged rs) = log := by rw [posted,tagged,NativePosting.full_mark]
  rw [← Bool.not_eq_true,checked h posted]
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    apply fail
    intro k
    by_cases seen : k ∈ touchedKeys log
    · exact Nat.le_of_not_gt fun bad => none ⟨k,seen,by rw [amount h posted]; exact bad⟩
    · rw [NativeEffectCheck.absent _ _ _ (by rw [eq]; exact seen)]
      exact Nat.zero_le _
  · rintro ⟨k,_,bad⟩ ok
    rw [amount h posted] at bad
    exact (Nat.not_lt.mpr (ok k)) bad

theorem protect (h : Settlement m w v t os rs) (posted : log = trace (segments rs))
    (pass : within w.numeric.ledger (os.map m.event) log limit = true) (i : Nat) (k : AssetKey) :
    total cost k w.numeric.ledger (log.take i) ≤
      volume (fun e => paid k e - received k e) (os.map m.event) + limit k := by
  have valid := h.budget.mpr ((checked h posted).mp pass)
  have result := h.protect valid (List.take_append_drop i (tagged rs)).symm k
  have eq : full (tagged rs) = log := by rw [posted,tagged,NativePosting.full_mark]
  rw [← eq,full,← List.map_take]
  exact result

theorem exactBalances (h : Settlement m w v t os rs) (posted : log = trace (segments rs))
    (pass : within w.numeric.ledger (os.map m.event) log (fun _ => 0) = true) :
    Matches m t v.numeric.ledger :=
  h.exact fun k => Nat.eq_zero_of_le_zero ((checked h posted).mp pass k)

end SoraSwap.NativeC10Charges

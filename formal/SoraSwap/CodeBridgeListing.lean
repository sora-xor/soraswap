/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgePlan
import SoraSwap.CodeBridgeTrace

/-! The fee, recorded fields and listing can commit only together.
A treasury listing records the configured fee without charging itself. -/
namespace SoraSwap.CodeBridgeListing
open BridgeCustody (Book)
open CodeBridgeSelect (Registration listing)
open CodeBridgeMachine (interpret)
open CodeBridgePost (listed charged exempt)
open CodePolicy (Loaded)
open Ledger (Admit Asset)

variable {n : Nat}

def fee (r : Registration n) : Option (Ledger.Op n) :=
  if r.caller ≠ r.treasury ∧ r.fee > 0 then
    some ⟨r.coin,.transfer r.caller r.treasury r.fee⟩ else none

def allowed (s : Book n) (r : Registration n) : Prop :=
  r.enabled = true ∧ (s.entries r.key).isNone ∧
    r.home ≥ 0 ∧ r.decimals ≥ 0 ∧ r.decimals ≤ 28

instance (s : Book n) (r : Registration n) : Decidable (allowed s r) := by
  unfold allowed; infer_instance

def preview (f : CodeImage.File) (s : Book n) (r : Registration n) :=
  (interpret f (.register (listing s r))).bind (CodeBridgeStore.register s r)

def execute (f : CodeImage.File) (auth : Admit n) (s : Book n) (r : Registration n) :=
  (preview f s r).bind fun p => (CodeBridgeDecode.post auth s.ledger p).map Prod.fst

variable {x : Loaded} {s t : Book n} {auth : Admit n} {r : Registration n}

theorem proposed (ok : CodeBridgeImage.Checked x) :
    preview x.file s r = if allowed s r then some (listed s r (fee r)) else none := by
  rw [preview,CodeBridgeTrace.image ok,Option.bind_some]
  simp only [allowed,listing,fee]
  by_cases enabled : r.enabled = true <;> by_cases hit : (s.entries r.key).isSome = true
  all_goals
    have flip : (s.entries r.key).isNone = !(s.entries r.key).isSome := by
      cases s.entries r.key <;> rfl
    simp only [flip]
    simp [enabled,hit]
  all_goals repeat' first | rfl | split | contradiction | omega

theorem registered (ok : CodeBridgeImage.Checked x) :
    execute x.file auth s r =
      BridgeCustody.Projection.register auth s r.enabled r.treasury r.caller
        r.coin r.fee r.key r.asset r.home r.decimals := by
  rw [execute,proposed ok]
  unfold BridgeCustody.Projection.register
  by_cases h : allowed s r
  · rw [ite_eq_left h]
    unfold allowed at h
    simp only [guard,h,fee]
    split <;> simp [CodeBridgeDecode.post,listed,Settlement.effect]
    cases Ledger.step auth s.ledger ⟨r.coin,.transfer r.caller r.treasury r.fee⟩ <;> rfl
  · rw [ite_eq_right h]
    unfold allowed at h
    simp only [guard,h,↓reduceIte]
    rfl

theorem rollback (ok : CodeBridgeImage.Checked x)
    (due : r.caller ≠ r.treasury ∧ r.fee > 0)
    (denied : Ledger.step auth s.ledger ⟨r.coin,.transfer r.caller r.treasury r.fee⟩ = none) :
    execute x.file auth s r = none ∧ (execute x.file auth s r).getD s = s := by
  rw [registered ok,BridgeCustody.Projection.register,ite_eq_left due,denied]
  simp

end SoraSwap.CodeBridgeListing

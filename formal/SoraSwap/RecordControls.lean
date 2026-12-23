/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RecordBinding

/-! Boundary controls on prefix widths, asset call identity and exact record comparison. -/
namespace SoraSwap.RecordControls

open AssetABI (Param Signature)
open AssetSignatures (all)
open RecordProof (verify Encoded)
open CompactField (prefixBytes)
open NoritoChecksum (Bytes)

def amount : List Param := [⟨"amount",.quantity⟩]

theorem aliases :
    (⟨"cover.policy_manager.fund_reserve",amount⟩ : Signature) ∈ all ∧
    (⟨"farms.farm.fund_rewards",amount⟩ : Signature) ∈ all ∧
    "cover.policy_manager.fund_reserve" ≠ "farms.farm.fund_rewards" := by decide +kernel

theorem boundaries :
    prefixBytes 0 = [0] ∧ prefixBytes 127 = [127] ∧ prefixBytes 128 = [128,1] ∧
    prefixBytes 255 = [255,1] ∧ prefixBytes 256 = [128,2] ∧
    prefixBytes 16383 = [255,127] := by decide +kernel

theorem reordered : EntrySchema.encode [⟨"a",.quantity⟩,⟨"b",.quantity⟩] ≠
    EntrySchema.encode [⟨"b",.quantity⟩,⟨"a",.quantity⟩] := by
  rw [Ne,SchemaOrder.injective]
  · decide
  · simp [EntrySchema.Small,ClientEcho.utf8]; decide
  · simp [EntrySchema.Small,ClientEcho.utf8]; decide

theorem absent : RecordData.output [] [] = none := by rfl

variable {ps : List Param} {vs : AssetValues.Values} {raw : Bytes}

theorem appended (ok : Encoded ps vs raw) (extra : Bytes) (nonempty : extra ≠ []) :
    verify ps (raw ++ extra) ≠ some vs := by
  rw [Ne,RecordProof.known ok]
  intro eq
  have len := congrArg List.length eq
  rw [List.length_append] at len
  exact nonempty (List.length_eq_zero_iff.mp (by omega))

theorem shortened (ok : Encoded ps vs raw) (n : Nat) (smaller : n < raw.length) :
    verify ps (raw.take n) ≠ some vs := by
  rw [Ne,RecordProof.known ok]
  intro eq
  have len := congrArg List.length eq
  rw [List.length_take] at len
  omega

theorem substituted (ok : Encoded ps vs raw) (other : Bytes)
    (changed : EntryRecord.restore raw ≠ EntryRecord.restore other) :
    verify ps other ≠ some vs := by
  rw [Ne,RecordProof.known ok]
  exact fun eq => changed (congrArg EntryRecord.restore eq.symm)

end SoraSwap.RecordControls

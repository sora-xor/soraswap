/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericCoverage
import SoraSwap.ArgumentHash

/-! Positive and negative examples for the nominal numeric types and schema ordering. -/
namespace SoraSwap.NumericControls

open NumericScalar (Scalar Valid value)
open NumericFrame (body frame envelope parse parseFrame header)
open ArgumentHash (hex)
open NumericRecord (atom atoms)
open AssetValues (Values)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def reserve : Scalar := ⟨.quantity,1,0⟩

theorem funded : Valid reserve ∧ value reserve = .quantity (10^28) ∧
    hex (body reserve) = "010000000100" ∧
    hex (envelope reserve) =
      "0010010000002e4e5254300000e4769984c81ce0e8b678f2eb06274ee3000600000000000000f541369a1e855964000100000001005c526bf30f0856d038a30e0262c37b082c80e8a249b647d6029d35ea02085489" := by decide +kernel

theorem nominal : envelope reserve ≠ envelope ⟨.decimal,1,0⟩ ∧
    envelope reserve ≠ envelope ⟨.integer,1,0⟩ ∧
    parseFrame .integer (frame reserve) = none := by decide +kernel

theorem invalid :
    parseFrame .quantity (frame ⟨.quantity,-1,0⟩) = none ∧
    parseFrame .decimal (frame ⟨.decimal,10,1⟩) = none ∧
    parseFrame .quantity (frame ⟨.quantity,1,29⟩) = none ∧
    parseFrame .integer (frame ⟨.integer,2^511,0⟩) = none := by decide +kernel

def redundant : List UInt8 := [2,0,0,0,1,0]

theorem nonminimal : parseFrame .integer (header .integer redundant ++ redundant) = none :=
  by decide +kernel

theorem tamper : parse ((envelope reserve).dropLast) = none ∧
    parse (envelope reserve ++ [0]) = none ∧
    parse (PointerEnvelope.wrap 0x12 (frame reserve)) = none := by decide +kernel

def policy : Values :=
  [("lower_bound",.decimal (10^28)),("upper_bound",.decimal (2*10^28)),
   ("payout_amount",.quantity (3*10^28)),("term_slots",.integer 50),
   ("breach_duration_slots",.integer 2),("required_observations",.integer 4),
   ("covered_notional",.quantity (5*10^28)),("premium_paid",.quantity (10^28))]

def params := AssetValues.schema policy
def args := ArgumentObject.ordered (NumericRecovery.fields policy)

theorem policy_checked :
    AssetABI.Signature.mk "cover.policy_manager.register_policy" params ∈ AssetSignatures.all ∧
    NumericCoverage.onlyNumbers params = true ∧ args ≠ NumericRecovery.fields policy ∧
    AssetValues.decode args params = some policy := by decide +kernel

theorem policy_recovered :
    NumericRecord.Checked params policy ∧
    NumericRecord.restore params (atoms policy) = some policy :=
  ⟨NumericRecord.checked policy_checked.2.2.2,NumericRecord.recover policy_checked.2.2.2⟩

end SoraSwap.NumericControls

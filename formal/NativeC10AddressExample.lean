/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Address

/-!
Public ALICE fixture from iroha_test_samples. The two address literals
are contract_address/root_first and root_second in iroha_data_model's
manual_scalar_identity_frames.json. The first is also the cross-SDK
deployment in smart_contract.rs. Only the public key is needed.
-/
namespace SoraSwap.NativeC10AddressExample
open NativeC10Address
open SigningFiles (Bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def network : Bytes :=
  [50,201,3,229,179,73,126,52,194,184,68,235,254,138,57,193,
   158,108,248,249,93,68,193,255,184,186,157,203,66,249,17,73]

def alice : Bytes :=
  [206,127,164,108,157,206,126,164,177,37,226,227,107,219,99,234,
   51,7,62,117,144,172,146,129,106,225,232,97,183,4,139,3]

def deployer : Bytes :=
  [4,1,242,31,111,70,99,167,213,83,115,96,187,218,178,21,247,66,
   88,201,70,27,126,210,132,166,120,207,18,229,249,83,98,77,
   18,137,81,171,170,119,229,52,234,254,190,20,138,92,55,69]

def first : Deployment := ⟨network,deployer,0,7⟩
def second : Deployment := ⟨network,deployer,9,8⟩

def universal := "irohac1qyqqqqqqqqqqqqzudkaymtar80ks74yh9u6nftj5antqjcs7h0p72"
def spaceNine := "irohac1qyqqqqqqqqqqqztdwv38rutktgnafefsar52msnnl08j7ucluq7kl"

def firstBody : Bytes :=
  [1,0,0,0,0,0,0,0,0,92,109,186,77,175,163,59,237,15,84,151,47,53,52,174,84,236,214,9,98]
def secondBody : Bytes :=
  [1,0,0,0,0,0,0,0,9,109,115,34,113,241,118,90,39,212,229,48,232,232,173,194,115,251,207,47,115]

def firstSubject : Bytes :=
  [20,0,231,7,10,55,30,229,10,164,165,237,190,121,162,207,39,100,
   245,140,154,253,75,138,190,126,220,120,127,205,167,66,20,250,
   245,216,22,17,144,216,56,93,207,69,205,190,153,221,189,243]
def secondSubject : Bytes :=
  [20,0,113,76,183,231,220,83,103,217,192,179,155,132,184,207,251,245,
   235,102,151,77,158,100,14,232,66,29,212,248,81,93,40,119,
   55,106,248,96,214,68,151,139,112,206,127,113,87,248,117,84]

-- Separately pinned by contract_address_subject_is_the_protocol_account_of_the_literal.
def literal := "irohac1qyqqqqqqqqqqqqpze5aq5vfxha4qlvu4q80e0ff4yesw50c37z96q"
def literalSubject : Bytes :=
  [20,0,232,168,122,105,181,70,63,96,235,230,216,32,143,221,65,183,
   249,178,251,59,212,200,196,158,185,101,112,218,142,133,241,191,
   252,55,196,167,90,0,121,89,112,62,135,111,63,2,80,128]

theorem account : AccountHeader.identifier alice = deployer := by
  decide +kernel

theorem sdkPayload : payload first = firstBody := by
  decide +kernel

theorem scopedPayload : payload second = secondBody := by
  decide +kernel

theorem sdkAddress : derive first = universal := by
  rw [derive,sdkPayload]
  decide +kernel

theorem scopedAddress : derive second = spaceNine := by
  rw [derive,scopedPayload]
  decide +kernel

theorem decode :
    parse universal = some firstBody ∧ dataspace universal = some 0 ∧
    parse spaceNine = some secondBody ∧ dataspace spaceNine = some 9 := by
  have a := address first
  have b := address second
  rw [sdkAddress,sdkPayload] at a
  rw [scopedAddress,scopedPayload] at b
  exact ⟨a.1,a.2,b⟩

theorem sdkIdentifier : identifier universal = firstSubject := by
  decide +kernel

theorem scopedIdentifier : identifier spaceNine = secondSubject := by
  decide +kernel

theorem literalIdentifier : dataspace literal = some 0 ∧ identifier literal = literalSubject := by
  decide +kernel

theorem subjects :
    (identifier (derive first)).length = 50 ∧ (identifier (derive second)).length = 50 ∧
    identifier (derive first) ≠ identifier (derive second) ∧ identifier (derive first) ≠ deployer := by
  rw [sdkAddress,scopedAddress,sdkIdentifier,scopedIdentifier]
  decide +kernel

-- Independent negatives for these specific deployments, without an
-- assumption that distinct preimages always give distinct identifiers.
theorem changedNonce : derive {first with nonce := 8} ≠ universal := by
  decide +kernel

theorem changedSpace : derive {first with space := 9} ≠ universal := by
  decide +kernel

theorem changedNetwork : derive {first with network := 51 :: network.tail} ≠ universal := by
  decide +kernel

theorem changedChecksum :
    parse "irohac1qyqqqqqqqqqqqqzudkaymtar80ks74yh9u6nftj5antqjcs7h0p73" = none := by
  decide +kernel

-- Rust's generic decoder also accepts a Bech32 checksum. The verifier
-- deliberately accepts only the Bech32m form emitted by deployment.
theorem oldChecksum :
    parse "irohac1qyqqqqqqqqqqqqzudkaymtar80ks74yh9u6nftj5antqjcsttldmg" = none := by
  decide +kernel

theorem changedVersion : parse (render (2 :: firstBody.tail)) = none := by
  decide +kernel

end SoraSwap.NativeC10AddressExample

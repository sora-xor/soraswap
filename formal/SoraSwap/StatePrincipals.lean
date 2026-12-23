/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateCell
import SoraSwap.StateIndex
import SoraSwap.IdentifierSamples
import SoraSwap.EdVectors

/-! Synthetic cover principal records. The custody account and settlement
    definition use the public testnet and UUID examples from IdentifierVectors.
    Policy 5 belongs to a distinct RFC 8032 test account. The deployment
    labels below are synthetic and do not identify a live contract. -/
namespace SoraSwap.StatePrincipals
open StateCell (Codec Slot base select path decode)
open StateRoot (Bytes utf8 key sharedBits)
open StatePoint (Store Proof commitment verify)
open StateOpening (prove)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

def codec : Codec := ⟨IdentifierSamples.profile,369⟩
def owner := "cover.policy_manager"
def address := owner
def otherAddress := "cover.policy_manager.second"
def scope := "sc/e33429639501730fe767259dd272ed68a47149e30da973c227f155f309068057/"

def custody := "testQｺK1ｽevヰhﾄヰKｱCﾀpFﾊsｾW3mヱSPJﾚqｦﾖｾB2ﾉｿWeﾔﾊhpﾒfQqﾓｷScｺｽｶdﾜﾖｽﾇﾂYQFBX1"
def settlement := "4Zust3cNxfvUrJRuFjSMmNXho9rF"
def accountId : Identifier.Id := .account (AccountHeader.identifier EdVectors.public1.val)
def holderId : Identifier.Id := .account (AccountHeader.identifier EdVectors.public2.val)
def holder := Identifier.text codec.network holderId
def assetId : Identifier.Id :=
  .asset [0,17,34,51,68,85,70,119,136,153,170,187,204,221,238,255]

def record (x : Identifier.Id) :=
  StateRecord.pack (StateRecord.Shape.scalar (Identifier.kind x).abi).digest
    [IdentifierFrame.envelope x]

def accountRaw := record accountId
def assetRaw := record assetId
def holderRaw := record holderId
def accountPath := utf8 (scope ++ "CoverAccount")
def assetPath := utf8 (scope ++ "CoverSettlementAsset")
def policyKey := StateRecord.pack (StateRecord.Shape.scalar .integer).digest
  [NumericFrame.envelope ⟨.integer,5,0⟩]
def holderPath := utf8 (scope ++ "CoverPolicyOwner/") ++ CanonicalRequest.hex policyKey

def accountSlot : Slot := ⟨⟨"CoverAccount",none,.scalar .account⟩,0,"",.account⟩
def assetSlot : Slot := ⟨⟨"CoverSettlementAsset",none,.scalar .asset⟩,0,"",.asset⟩
def holderSlot : Slot := ⟨⟨"CoverPolicyOwner",some .integer,.scalar .account⟩,0,"",.account⟩

theorem account :
    select owner "CoverAccount" none = some accountSlot ∧
    path codec address "CoverAccount" none = some accountPath ∧
    decode codec accountSlot (some accountRaw) = some (some (.account custody)) ∧
    decode codec accountSlot (some assetRaw) = none := by
  decide +kernel

theorem asset :
    select owner "CoverSettlementAsset" none = some assetSlot ∧
    path codec address "CoverSettlementAsset" none = some assetPath ∧
    decode codec assetSlot (some assetRaw) = some (some (.asset settlement)) ∧
    decode codec assetSlot (some (StateRecord.pack (StateRecord.Shape.scalar .asset).digest
      [IdentifierFrame.envelope accountId])) = none := by
  decide +kernel

theorem policy_owner :
    select owner "CoverPolicyOwner" (some (.integer 5)) = some holderSlot ∧
    path codec address "CoverPolicyOwner" (some (.integer 5)) = some holderPath ∧
    decode codec holderSlot (some holderRaw) = some (some (.account holder)) ∧
    holder ≠ custody ∧ select owner "CoverPolicyOwner" none = none ∧
    select owner "CoverPolicyOwner" (some (.quantity 5)) = none := by
  decide +kernel

/-- The policy key starts with bit 0. The two scalar keys start with
    bits 10 and 11 respectively, so both forks have canonical prefixes. -/
def tree : StateTree.Tree :=
  .fork 0 (sharedBits (key holderPath) 0) (.entry holderPath holderRaw)
    (.fork 1 (sharedBits (key accountPath) 1) (.entry accountPath accountRaw)
      (.entry assetPath assetRaw))

def db : Store := some tree
def accountProof : Proof := prove accountPath db
def assetProof : Proof := prove assetPath db
def holderProof : Proof := prove holderPath db
def proofs := [accountProof,assetProof,holderProof]
def events : List StateJournal.Event :=
  [.get accountPath (some accountRaw),.get assetPath (some assetRaw),
   .get holderPath (some holderRaw),.payment]

theorem indexed : StateIndex.Indexed 0 tree := by
  simp only [tree,StateIndex.Indexed,StateIndex.side,StateIndex.entries,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide +kernel

theorem scope_binding :
    StateJournal.accepts (commitment db) proofs events = true ∧
    verify (commitment db) (base otherAddress "CoverAccount") accountProof = false ∧
    verify (commitment db) (base otherAddress "CoverSettlementAsset") assetProof = false ∧
    verify (commitment db) accountPath holderProof = false := by
  decide +kernel

theorem scalar_openings :
    verify (commitment db) accountPath accountProof = true ∧
    verify (commitment db) assetPath assetProof = true := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp scope_binding.1).1).2
  simp only [StateJournal.verified,proofs,List.all_cons,Bool.and_eq_true] at checked
  exact ⟨checked.1,checked.2.1⟩

end SoraSwap.StatePrincipals

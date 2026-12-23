/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Address
import SoraSwap.GrantVectors

/-! Account bytes used for the D7 grant come from the canonical
deployed address and the protocol-class account identifier. -/
namespace GrantAddress
open SoraSwap
open NativeC10Address (identifier derive subject Deployment)
open GrantAccount (encode protocol read)
open GrantVectors (data)
open NativeOwnerRules (Encoding owner)
open StateRoot (Bytes)

def account (address : String) := encode (identifier address)

theorem canonical (address : String) :
    read (account address) = some (identifier address) ∧ (account address).length = 58 := by
  have valid : protocol (identifier address) = true :=
    Bool.and_eq_true_iff.mpr ⟨NativeC10Address.protocol address,rfl⟩
  exact ⟨GrantAccount.exact.mpr ⟨valid,rfl⟩,GrantAccount.size valid⟩

theorem same (enc : Encoding) (a b : String) :
    subject enc a = subject enc b ↔ account a = account b := by
  constructor
  · intro hit
    exact congrArg encode (enc.injective (NativeC10Address.protocol a)
      (NativeC10Address.protocol b) hit)
  · intro hit
    exact congrArg enc.name (GrantAccount.injective hit)

theorem distinct (enc : Encoding) (address : String) (key : SigningBoundary.Seed) :
    subject enc address ≠ owner enc key ∧
      account address ≠ encode (AccountHeader.identifier key.val) :=
  ⟨NativeC10Address.separate enc address key,GrantAccount.separate
    (GrantAccount.exact.mp (canonical address).1).1 key.val⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def sample : Deployment := ⟨data "network",data "deployer",4,7⟩

theorem deployed :
    NativeC10Address.be 8 sample.space.toNat = data "space" ∧
    NativeC10Address.be 8 sample.nonce.toNat = data "nonce" ∧
    StateRoot.utf8 (derive sample) = data "address" ∧
    identifier (derive sample) = GrantVectors.subject := by decide +kernel

theorem native :
    account (derive sample) = PurposeVectors.subject ∧
    QuantityAuthority.digest (account (derive sample)) = (QuantityVectors.grant "0.0").authority := by
  have bytes : account (derive sample) = GrantVectors.account :=
    (congrArg encode deployed.2.2.2).trans GrantVectors.encoded.2.2.2.1
  exact ⟨bytes.trans GrantVectors.ordinary.1,(congrArg QuantityAuthority.digest bytes).trans
    (GrantVectors.ordinary.2.2.1.trans GrantVectors.ordinary.2.2.2)⟩

end GrantAddress

open Lean in
run_elab do
  for name in #[
      `GrantAddress.canonical,
      `GrantAddress.same,
      `GrantAddress.distinct,
      `GrantAddress.deployed,
      `GrantAddress.native] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Controller
import NativeC10AddressExample

/-!
Exercise controller selection separately from cryptography with the
public ALICE fixture. The verifier below is a test double.
-/
namespace SoraSwap.NativeC10ControllerExample
open SigningFiles (Bytes)
open NativeC10AddressExample (alice deployer)
open NativeC10Controller (Public tagged decode History policy)
open NativeOwnerRules (bigEndian)
open NativeC10Manifest (Key authorized)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def pk : Public := ⟨alice,by decide⟩
def key : Key := ⟨9,3⟩
def shared : Bytes := [12,0] ++ List.replicate 48 7
def protocol : Bytes := [20,0] ++ List.replicate 48 7

def history (id : Bytes) (keys : Option (List Bytes)) : History :=
  ⟨256,[],fun _ => some id,fun _ _ => keys,
    fun raw msg _ => decide (raw = alice ∧ msg = [1,2,3])⟩

def allows (id : Bytes) (keys : Option (List Bytes)) (raw : Bytes) :=
  let trust := NativeC10Publisher.trust [] [] (policy bigEndian (history id keys))
  (trust.publisher key).any fun submitter => authorized trust key submitter raw

theorem single : allows deployer none (tagged pk) = true ∧
    allows deployer none alice = false ∧ allows deployer none ([0xed,1,31] ++ alice) = false ∧
    allows deployer none (tagged pk ++ [0]) = false := by
  decide +kernel

theorem classes : allows shared (some [[],tagged pk]) (tagged pk) = true ∧
    allows shared (some [alice]) (tagged pk) = false ∧
    allows shared none (tagged pk) = false ∧
    allows protocol (some [tagged pk]) (tagged pk) = false ∧
    allows shared.tail (some [tagged pk]) (tagged pk) = false := by
  decide +kernel

theorem verifier : let check := (policy bigEndian (history deployer none)).verify
    check (tagged pk) [1,2,3] (List.replicate 64 0) = true ∧
    check (tagged pk) [1,2] (List.replicate 64 0) = false ∧
    check (tagged pk) [1,2,3] (List.replicate 63 0) = false ∧
    check alice [1,2,3] (List.replicate 64 0) = false := by
  decide +kernel

end SoraSwap.NativeC10ControllerExample

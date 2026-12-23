/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Refusal
import NativeC10AddressExample

/-!
Boundary examples on public address fixtures. The signature and codec
functions below are intentionally small test doubles. These examples
check policy and data flow, not a live manifest signature.
-/
namespace SoraSwap.NativeC10RegistryExample
open NativeC10Lifecycle (Control Hold valid held Marker permits unchanged)
open NativeC10Manifest (Trust Key Body Manifest expected verify)
open NativeC10Registry (Context State address inScope instanceAt)
open NativeC10AddressExample (first second network universal spaceNine sdkAddress scopedAddress)
open NativeOwnerRules (bigEndian)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def key : Key := ⟨9,56⟩
def grant := expected key ⟨"warehouse",["AssetOps"],
    [⟨"vaults.manager","redeem",12,.kotoage,.permission "AssetOps"⟩]⟩
def request : Body := ⟨grant,[1,2,3]⟩
def published : Manifest := ⟨request,some ⟨[9],[10]⟩⟩
def testPolicy : Trust where
  c10Profile := [10,1]
  publisher k := if k = key then some ⟨7⟩ else none
  controller _ a := if a.id = 7 then some .single else none
  binds _ k := decide (k = [9])
  encode b := if b = request then some [44] else none
  verify k f sig := decide (k = [9] ∧ f = [44] ∧ sig = [10])

theorem signaturePolicy :
    verify testPolicy key published = true ∧
    verify testPolicy key {published with provenance := none} = false ∧
    verify testPolicy key {published with provenance := some ⟨[9],[11]⟩} = false ∧
    verify testPolicy key {published with body := {request with complete := [1,3]}} = false ∧
    verify testPolicy key {published with body := {request with fields := {grant with abi := none}}} = false ∧
    verify testPolicy ⟨0,56⟩ published = false ∧
    verify {testPolicy with controller := fun _ _ => some .protocol} key published = false ∧
    verify {testPolicy with controller := fun _ _ => some (.multisig [[7],[9]])} key published = true ∧
    verify {testPolicy with controller := fun _ _ => some (.multisig [[7]])} key published = false := by
  decide +kernel

def hold : Hold := ⟨1,2,3,"pause",8,10⟩
def control : Control := ⟨1,.direct ⟨7⟩,.account ⟨7⟩,none,false,some 56,some 56,1,some hold⟩

theorem records :
    valid control = true ∧
    valid {control with version := 2} = false ∧
    valid {control with revision := 0} = false ∧
    valid {control with pendingOwner := some (.account ⟨7⟩)} = false ∧
    valid {control with retained := some 55} = false ∧
    valid {control with owner := .parliament,delegated := true} = false ∧
    valid {control with origin := .parliament ⟨7⟩ 0 2} = false ∧
    valid {control with hold := some {hold with reason := "　 "}} = false ∧
    valid {control with hold := some {hold with expires := 8}} = false ∧
    valid {control with hold := some {hold with expires := 3608}} = true ∧
    valid {control with hold := some {hold with expires := 3609}} = false ∧
    held 7 control = false ∧ held 8 control = true ∧ held 9 control = true ∧
    held 10 control = false := by decide +kernel

theorem transitions :
    permits .invalid 56 .kotoage = false ∧ permits .absent 56 .view = true ∧
    permits .absent 56 .hajimari = false ∧ permits (.hajimari 1 56) 56 .hajimari = true ∧
    permits (.kaizen 2 55 56) 56 .kaizen = true ∧ permits (.kaizen 2 55 56) 56 .view = false ∧
    permits (.kaizen 2 55 56) 56 .kotoage = false ∧ permits (.kaizen 2 55 56) 55 .kaizen = false ∧
    unchanged (.kaizen 2 55 56) (.kaizen 3 55 56) 56 (some 56) = false ∧
    unchanged (.kaizen 2 55 56) (.kaizen 2 54 56) 56 (some 56) = false := by
  decide +kernel

def ctx : Context := ⟨network,7,some (.privateSpace 9),
  fun name => if name = spaceNine then some second else if name = universal then some first else none,
  testPolicy⟩

def sample (id : Iroha.AccountId) : State where
  transaction := some 9
  currentSpace := some 9
  records _ := some ⟨id,control⟩
  active _ := some 56
  markers _ := .absent
  reverse _ := none
  aliases := []
  present _ := true
  grants := ⟨fun _ => some [],fun _ => [],fun _ => none⟩
  catalog := ⟨fun _ => false,fun _ => none,fun _ => none,fun _ => none⟩

theorem isolation :
    inScope ctx (sample ⟨1⟩) 9 = true ∧
    inScope ctx (sample ⟨1⟩) 0 = false ∧
    inScope ctx {sample ⟨1⟩ with currentSpace := some 8} 9 = false ∧
    inScope ctx {sample ⟨1⟩ with transaction := none} 9 = false ∧
    inScope {ctx with root := none} (sample ⟨1⟩) 9 = false ∧
    inScope {ctx with root := some .global} (sample ⟨1⟩) 0 = true := by
  decide +kernel

theorem identity :
    let s := sample (NativeC10Address.subject bigEndian spaceNine)
    (instanceAt ctx bigEndian s spaceNine).isSome = true ∧
    instanceAt {ctx with height := 8} bigEndian s spaceNine = none ∧
    (instanceAt {ctx with height := 10} bigEndian s spaceNine).isSome = true ∧
    instanceAt ctx bigEndian {s with present := fun _ => false} spaceNine = none ∧
    instanceAt ctx bigEndian {s with active := fun _ => some 57} spaceNine = none ∧
    instanceAt ctx bigEndian (sample ⟨0⟩) spaceNine = none := by
  decide +kernel


theorem networkIdentity :
    NativeC10Registered.networkOK ctx network = true ∧
    NativeC10Registered.networkOK ctx (network.set 0 51) = false ∧
    NativeC10Registered.networkOK ctx (network.set 31 74) = false ∧
    NativeC10Registered.networkOK {ctx with network := network.take 31}
      (network.take 31) = false := by
  decide +kernel

end SoraSwap.NativeC10RegistryExample

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubLayout
import SoraSwap.StatePrincipals

/-! Sample physical KRV1 scalars from the initialized hub layout.
Use public account and asset fixtures and a synthetic hub address. -/
namespace SoraSwap.CodeC10HubCellChecks
open CodeC10HubLayout (Field fields owner slot cells load paths)
open StateCell (Codec base project)
open StatePrincipals (codec accountRaw assetRaw custody settlement policyKey)
open StatePoint (Store Proof commitment)
open StateOpening (prove)
open StateRoot (Bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512
set_option Elab.async false

def vault : Field := ("VaultAccount",.account)
def token : Field := ("N3xAsset",.asset)
def fee : Field := ("MintFeeBps",.integer)
def basket : Field := ("BasketUsdt",.quantity)

theorem declared : vault ∈ fields ∧ token ∈ fields ∧ fee ∈ fields ∧ basket ∈ fields := by
  decide +kernel

private theorem decoded {raw : Bytes} {v : AssetValues.Value} {s : StateCell.Slot}
    (h : StateCell.decode codec s (some raw) = some (some v)) : project codec s raw = some v := by
  obtain ⟨w,hit,target⟩ := Option.map_eq_some_iff.mp h
  cases target
  exact hit

theorem identifiers :
    project codec (slot vault) accountRaw = some (.account custody) ∧
    project codec (slot token) assetRaw = some (.asset settlement) := by
  exact ⟨decoded StatePrincipals.account.2.2.1,decoded StatePrincipals.asset.2.2.1⟩

def reserve : Bytes :=
  StateRecord.pack (StateRecord.Shape.scalar .quantity).digest
    [NumericFrame.envelope ⟨.quantity,25,2⟩]

theorem numbers :
    project codec (slot fee) policyKey = some (.integer 5) ∧
    project codec (slot basket) reserve = some (.quantity (25*10^26)) := by
  decide +kernel

def badAmount : Bytes :=
  StateRecord.pack (StateRecord.Shape.scalar .quantity).digest
    [NumericFrame.envelope ⟨.integer,5,0⟩]

theorem wrong :
    project codec (slot vault) assetRaw = none ∧
    project codec (slot fee) reserve = none ∧
    project codec (slot basket) badAmount = none ∧
    project codec (slot basket) (reserve ++ [0]) = none := by
  decide +kernel

theorem readback (address : String) (s : StateJournal.Image)
    (a : s (base address "VaultAccount") = some accountRaw)
    (b : s (base address "N3xAsset") = some assetRaw)
    (c : s (base address "MintFeeBps") = some policyKey)
    (d : s (base address "BasketUsdt") = some reserve) :
    cells codec address s [token,vault,basket,fee] = some
      [.asset settlement,.account custody,.quantity (25*10^26),.integer 5] := by
  simp only [cells,show token.1 = "N3xAsset" from rfl,show vault.1 = "VaultAccount" from rfl,
    show basket.1 = "BasketUsdt" from rfl,show fee.1 = "MintFeeBps" from rfl,
    a,b,c,d,identifiers.1,identifiers.2,numbers.1,numbers.2,bind,pure,Option.bind_some]

theorem missing (address : String) (s : StateJournal.Image)
    (gap : s (base address "VaultAccount") = none) :
    cells codec address s fields = none := by
  cases h : cells codec address s fields with
  | none => rfl
  | some xs =>
    obtain ⟨_,_,_,seen,_⟩ := CodeC10HubLayout.entries h vault declared.1
    cases gap.symm.trans seen

theorem incomplete {c : Codec} {address : String} {root : StateRoot.Word} {ps : List Proof}
    (wrongCount : ps.length ≠ 22) : load c address root ps = none := by
  have unequal : ps.map Proof.path ≠ paths address := by
    intro h
    apply wrongCount
    simpa only [paths,List.length_map,CodeC10HubLayout.declared.1] using congrArg List.length h
  simp [load,guard,unequal]

def address := "test.hub"
def path := base address "VaultAccount"
def db : Store := some (.entry path accountRaw)
def point := prove path db

theorem isolated :
    StatePoint.verify (commitment db) path point = true ∧
    load codec address (commitment db) [point] = none := by
  exact ⟨StateOpening.complete path db (by decide) (by decide +kernel) (by decide +kernel),
    incomplete (by decide)⟩

end SoraSwap.CodeC10HubCellChecks

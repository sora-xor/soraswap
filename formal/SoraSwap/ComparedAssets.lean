/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAccess

/-! Complete bytecode reports must list exactly the public bundle and
    cover every cross-contract dependency, including read-only calls.
    Membership denotes successful local comparison of that public function.
    Identifying runtime targets and interpreting certificates are separate. -/
namespace SoraSwap.ComparedAssets
open AssetAccess

def covers (bundle : List Entry) (compared : List String) : Bool :=
  bundle.map Entry.name == compared &&
  bundle.all fun e => e.plan.imports.all compared.contains

variable {bundle : List Entry} {compared : List String}

theorem covers_iff :
    covers bundle compared = true ↔
    bundle.map Entry.name = compared ∧
      ∀ e ∈ bundle, ∀ f, Imported e.plan f → f ∈ compared := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, Plan.imports_iff]

def Checked (bundle : List Entry) (compared : List String) : Prop :=
  ∀ e ∈ bundle, ∀ op, Reach e.plan op →
    e.name ∈ compared ∧ e.mutable = true ∧ admit e op = true ∧
    (∀ f, Imported e.plan f → f ∈ compared) ∧
    (op ≠ .transfer → e.role = .assetOps ∧ e.name ∈ issuers op)

theorem checked (policy : approved bundle = true) (complete : covers bundle compared = true) :
    Checked bundle compared := by
  obtain ⟨names, imports⟩ := covers_iff.mp complete
  intro e member op path
  refine ⟨?_, mutating policy member path, approved_iff.mp policy e member op path,
    imports e member, supply policy member path⟩
  rw [← names]
  exact List.mem_map.mpr ⟨e, member, rfl⟩

/-- Exact local inventory alone is insufficient if a plan imports a view
    absent from the bundle. -/
theorem read_control :
    let plan := Plan.both (.via "view" .none) (.write .transfer)
    let root : Entry := ⟨"caller",true,.assetOps,plan⟩
    approved [root] = true ∧ [root].map Entry.name = ["caller"] ∧
      covers [root] ["caller"] = false := by decide +kernel

end SoraSwap.ComparedAssets

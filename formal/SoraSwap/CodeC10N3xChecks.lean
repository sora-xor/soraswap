/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCondition
import SoraSwap.CodeC10N3xSites

/-! Both inspections apply to the same compiled hub and both quote orders. -/
namespace SoraSwap.CodeC10N3xChecks
open CodeC10Policy (Loaded)
open CodeC10N3xCondition (check audit)

def review (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

structure Certified (x : Loaded) : Prop extends sites : CodeC10N3xSites.Certified x where
  branches : ∀ o, audit x.file o = true

def Covered (files : List Loaded) :=
  ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧ Certified x

theorem covered {files : List Loaded} (prior : CodeC10N3xSites.Covered files)
    (ok : files.all review = true) : Covered files := by
  obtain ⟨x,mem,owner,old⟩ := prior
  have scans : audit x.file .burn = true ∧ audit x.file .mint = true := by
    simpa [review,owner,check] using List.all_eq_true.mp ok x mem
  refine ⟨x,mem,owner,old,?_⟩
  intro o
  cases o
  · exact scans.1
  · exact scans.2

end SoraSwap.CodeC10N3xChecks

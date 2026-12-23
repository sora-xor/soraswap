/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletPortfolio
import NativeOperationExample

/-! One signed reserve. The payer and idle asset share a public key.
Check both statements using all six credential representations. -/
namespace SoraSwap.NativeWalletExample
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open NativePolicyExample (opening)
open NativeFunding (transfer payer vault)
open NativeScaleExamples (m)
open NativeWalletSelection (Target select view)
open NativeWalletCheck (check)
open NativeWalletMovements (project)
open NativeWalletCoverage (Report)
open NativePrivateRelease (Inspection)
open NativeEdInlineExample (Four four)
open NativePrivateExample (log inspection)
open SignedFunding (start unit root)
open SignedExample (sk pk)
open WalletRows (answer)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetBindings (all)
open FundingPlan (Flow)

variable {entries : List Entry} {table : List Rule} {e : Entry}
  {k : CoverExecution.Controls 2} {z : NativeProgram.Store}
  {v v' : AssetIntent.Ticket → SwapIntent.Venue 2}
  {h h' : AssetIntent.Ticket → N3xIntent.Snapshot 2} {pad : NativeFinite.Defaults}
  {out : NativeCompact.Record} {xs : List (PrivateHistory.Observation PermitFunding.people)}
  {a : Inspection}

def one : List Flow := [⟨unit,0⟩]

def Grouped (d : NativeSeries.Settings 2) (result : Option (List NativeCompact.Record)) : Prop :=
  let ok := fun asset => NativeWalletTotals.check d [main,idle] (m.id asset) result
  ok 7 [one] = true ∧ ok 7 [] = false ∧ ok 7 [one,one] = false ∧
  ok 8 [[]] = true ∧ ok 8 [] = false ∧ ok 9 [] = true ∧ ok 9 [[]] = false ∧
  NativeWalletTotals.spent [one] = unit ∧ NativeWalletTotals.spent [[]] = 0 ∧
  NativeWalletTotals.spent [] = 0

set_option maxRecDepth 8192 in
theorem controls (movement : events [out] = [transfer])
    (report : Report entries table all (settings v' h' pad) [main,idle]
      start opening [fund e k v h z] z [out] xs a) :
    Grouped (settings v' h' pad)
      (NativeRequest.release table all (settings v' h' pad) [main,idle]
        start opening [fund e k v h z] xs a) := by
  unfold Grouped
  dsimp only
  have eq (asset : Nat) (offers : List (List FundingPlan.Flow)) :=
    NativeWalletTotals.check_iff (asset := m.id asset) (offered := offers) report (by simp)
  simp only [Bool.eq_false_iff,ne_eq,eq,movement]
  change [one] = [one] ∧ [] ≠ [one] ∧ [one,one] ≠ [one] ∧
    ([[]] : List (List FundingPlan.Flow)) = [[]] ∧
    ([] : List (List FundingPlan.Flow)) ≠ [[]] ∧
    ([] : List (List FundingPlan.Flow)) = [] ∧
    ([[]] : List (List FundingPlan.Flow)) ≠ [] ∧ unit = unit ∧ 0 = 0 ∧ 0 = 0
  decide +kernel

def Results (d : NativeSeries.Settings 2) (result : Option (List NativeCompact.Record)) : Prop :=
  let who : Target := ⟨payer,pk⟩
  let read := fun t => view d [main,idle] t result
  let valid := fun t => check d [main,idle] t result
  Grouped d result ∧ read who = some one ∧ read ⟨m.key 8 0,pk⟩ = some [] ∧
  answer (read who) unit 0 = some (unit,0) ∧ answer (read who) unit 1 = some (0,unit) ∧
  answer (read who) (unit-1) 1 = none ∧ answer (read who) unit 2 = none ∧
  valid who one = true ∧ valid ⟨m.key 8 0,pk⟩ [] = true ∧ valid who [] = false ∧
  valid who (one ++ one) = false ∧ valid who [⟨0,unit⟩] = false ∧
  read ⟨vault,pk⟩ = none ∧ (∀ other, other ≠ pk → read ⟨payer,other⟩ = none) ∧
  view d [main,main] who result = none

set_option maxRecDepth 8192 in
theorem results (movement : events [out] = [transfer])
    (report : Report entries table all (settings v' h' pad) [main,idle]
      start opening [fund e k v h z] z [out] xs a) :
    Results (settings v' h' pad)
      (NativeRequest.release table all (settings v' h' pad) [main,idle]
        start opening [fund e k v h z] xs a) := by
  let d := settings v' h' pad
  let who : Target := ⟨payer,pk⟩
  let quiet : Target := ⟨m.key 8 0,pk⟩
  have pay := (report.all (by simp) main (.head _)).output
  have zero := (report.all (by simp) idle (.tail _ (.head _))).output
  unfold NativeWalletStatement.release at pay zero
  rw [movement] at pay zero
  have amt : project payer [transfer] = one := by decide +kernel
  have empty : project (m.key 8 0) [transfer] = [] := by decide +kernel
  change view d [main,idle] who _ = some (project payer [transfer]) at pay
  change view d [main,idle] quiet _ = some (project (m.key 8 0) [transfer]) at zero
  rw [amt] at pay
  rw [empty] at zero
  unfold Results
  dsimp only
  refine ⟨controls movement report,pay,zero,?_,?_,?_,?_,NativeWalletCheck.exact_check.mpr pay,
    NativeWalletCheck.exact_check.mpr zero,?_,?_,?_,?_,?_,?_⟩
  · rw [pay]; rfl
  · rw [pay]; rfl
  · rw [pay]; rfl
  · rw [pay]; rfl
  · rw [Bool.eq_false_iff,ne_eq,NativeWalletCheck.exact_check,pay]; decide +kernel
  · rw [Bool.eq_false_iff,ne_eq,NativeWalletCheck.exact_check,pay]; decide +kernel
  · rw [Bool.eq_false_iff,ne_eq,NativeWalletCheck.exact_check,pay]; decide +kernel
  · exact NativeWalletSelection.withheld.mpr (.inl rfl)
  · intro other diff
    apply NativeWalletSelection.withheld.mpr
    left
    cases hit : select d [main,idle] ⟨payer,other⟩ with
    | none => rfl
    | some b =>
      obtain ⟨listed,_,same,_⟩ := NativeWalletSelection.selected hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl <;> exact False.elim (diff same.symm)
  · exact NativeWalletSelection.withheld.mpr (.inl rfl)

def Denied (d : NativeSeries.Settings 2) (result : Option (List NativeCompact.Record)) : Prop :=
  (∀ t, view d [main,idle] t result = none ∧ ∀ ys, check d [main,idle] t result ys = false) ∧
  ∀ asset offered, NativeWalletTotals.check d [main,idle] asset result offered = false

theorem denied {d : NativeSeries.Settings 2} {result : Option (List NativeCompact.Record)}
    (no : result = none) : Denied d result := by
  refine ⟨?_,fun asset offered => by rw [no]; exact NativeWalletTotals.denied _ _ asset offered⟩
  intro t
  have off : view d [main,idle] t result = none := NativeWalletSelection.withheld.mpr (.inr no)
  exact ⟨off,fun _ => Bool.eq_false_iff.mpr
    (fun ok => by have yes := NativeWalletCheck.exact_check.mp ok; rw [off] at yes; contradiction)⟩

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let publish := NativeRequest.release table all d [main,idle] start opening bs
    let proof := NativeWalletPortfolio.Accounted entries table all d [main,idle] start opening bs z [out]
    (∀ lf, let xs := log sk lf
           proof xs (inspection true) ∧ Results d (publish xs (inspection true)) ∧
           Denied d (publish xs (inspection false)) ∧
           ∀ cut, Denied d (publish xs (NativeEdFileExample.echo cut))) ∧
    Four fun text =>
      let xs := NativeInlineExample.log
      let a := NativeInlineExample.inspection text (ClientEcho.utf8 "ok")
      proof xs a ∧ Results d (publish xs a) ∧
      Denied d (publish xs (NativeInlineExample.inspection text sk.val))

theorem verified (abi : AssetABI.Complete entries AssetSignatures.all)
    (cert : AssetBinding.Complete table AssetSignatures.all all)
    (prior : NativeRequestExample.Example entries table all) :
    Example entries table := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,good⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨movement,_,files,inline⟩ := good v' h' pad
  have audit {xs a} (seen : NativePrivateHistory.Linked EdPublic.derive [fund e k v h z] xs)
      (ok : NativeRequest.Report entries table all (settings v' h' pad) [main,idle]
        start opening [fund e k v h z] z [out] xs a) :
      Report entries table all (settings v' h' pad) [main,idle]
        start opening [fund e k v h z] z [out] xs a := by
    have signed := NativeSignedOperations.strengthen abi cert seen (fun _ => rfl)
      NativeFunding.matches_initial ok
    exact NativeWalletCoverage.report NativeFunding.matches_initial signed
      (NativeOperationReadings.visible seen (fun _ => rfl) signed)
  constructor
  · intro lf
    obtain ⟨ok,_,off,echo⟩ := files lf
    have proof := audit (NativeEdExample.linked lf e k v h z) ok
    exact ⟨NativeWalletPortfolio.combine proof (by simp),results movement proof,denied off,fun cut => denied (echo cut)⟩
  · apply four.mpr
    intro text spelling
    obtain ⟨ok,_,echo⟩ := four.mp inline text spelling
    have proof := audit (NativeEdInlineExample.linked e k v h z) ok
    exact ⟨NativeWalletPortfolio.combine proof (by simp),results movement proof,denied echo⟩

end SoraSwap.NativeWalletExample

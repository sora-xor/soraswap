/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentSecrets
import SoraSwap.FragmentOutput
import SoraSwap.CodeC10MoveReleaseExamples

/-! Synthetic fragments and the existing model population. No live data. -/
namespace SoraSwap.FragmentExamples
open CodeC10MoveRelease.Examples (people codecs input signerText)
open ClientEcho (utf8)
open FragmentSecrets (check)
open FragmentOutput (views)
open FragmentBudget (Bytes)

def sample : PrincipalPrivacy.Selection := ⟨id,codecs,input "chips",[],["chips"]⟩

def review (xs : List String) (k width : Nat) :=
  check sample (p := people) [] (views (xs.map utf8)) k width

theorem reorder :
    review ["ps","chi"] 1 5 = true ∧ review ["ps","chi"] 2 5 = false ∧
    review ["ps!chi"] 2 5 = false ∧ review ["ps!chi"] 1 5 = true := by
  decide +kernel

theorem window :
    review ["ip","h"] 2 4 = true ∧ review ["ip","h"] 2 3 = false ∧
    review ["chips"] 1 20 = false ∧ review ["note"] 2 5 = true := by
  decide +kernel

theorem encoding :
    review ["ps","ch\\u0069"] 2 5 = false ∧
    check sample (p := people) [] [utf8 "ps",utf8 "ch\\u0069"] 2 5 = true := by
  decide +kernel

theorem enrollment :
    check {sample with credentials := input "fruit"} (p := people) [] [] 2 5 = false ∧
    review [] 0 5 = false ∧ review [] 2 0 = false := by
  decide +kernel

def profile (ids : List Nat) : PrincipalPrivacy.Selection :=
  ⟨id,codecs,⟨none,none,ids.map signerText⟩,[3],[]⟩

def signed (event : BrowserSubmission.Event (people.context 2)) (ids : List Nat)
    (xs : List Bytes) (k : Nat) :=
  check (profile ids) (p := people) [.send 2 event] xs k 4

theorem signer (event : BrowserSubmission.Event (people.context 2)) :
    signed event [2,3] [[99]] 2 = true ∧
    signed event [2] [] 2 = false ∧ signed event [3] [] 2 = false ∧
    signed event [2,3] [[2,2]] 1 = true ∧ signed event [2,3] [[2,2]] 2 = false ∧
    signed event [2,3] [[3,3]] 2 = false := by
  simp only [signed,check,PrivateCoverage.ready,List.all_cons,List.all_nil,PrivateCoverage.covered]
  decide +kernel

end SoraSwap.FragmentExamples

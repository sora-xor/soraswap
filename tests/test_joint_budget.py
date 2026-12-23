# SPDX-License-Identifier: Apache-2.0
"""Kernel-check the joint cap even when a refund restores the account."""

import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_multi_signer import FORMAL, PROGRAM as MIXED

PROGRAM = "import SoraSwap.JointBudget\n" + MIXED + r"""
namespace MixedExample
open SoraSwap MultiSigner
open SignedFunding (unit)
open BrowserFunding (accepted)
open SignedBudget (released)

-- Two separate grants spend from one account. An untagged transfer
-- then returns everything. Grants here are synthetic host decisions.
def second : Call 3 := {bob with inv := {bob.inv with ops := [aOp]}}
def refund : Call 3 :=
  ⟨⟨cover,fun _ _ => true,[⟨7,.transfer 2 0 (2 * unit)⟩]⟩,none⟩
def shared : List Input :=
  [.observe delivery,.invoke refused,.invoke alice,.observe (.exposeKey 1),
    .invoke second,.invoke refund]

theorem sharedTimed : Timed users shared := by
  intro l x r split k req tag
  simp [shared,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,⟨rfl,rfl,_⟩ |
    ⟨_,rfl,_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩⟩⟩⟩ <;> cases tag
  · exact routeA List.mem_cons_self
  · exact routeA List.mem_cons_self
  · exact routeB (List.mem_cons_of_mem _ List.mem_cons_self)

theorem sharedMapped : AssetTrace.Mapped [cover,farm] (invocations shared) := by
  intro x mem
  change x ∈ [refused.inv,alice.inv,second.inv,refund.inv] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_,fun op seen => ?_⟩
    · first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp seen
      exact .here _

def limits : JointBudget.Limits := fun _ _ => unit
def books : JointBudget.Books := fun k => if k = 0 then [accepted.val] else []

example : (ledger opening shared).balance 7 0 = opening.balance 7 0 ∧
    JointBudget.incoming 7 0 (journal opening shared) = 2 * unit ∧
    JointBudget.spend 7 0 opening shared 0 = unit ∧
    JointBudget.spend 7 0 opening shared 1 = unit ∧
    JointBudget.outside [0] 7 0 (journal opening shared) = unit ∧
    JointBudget.outside [1,0] 7 0 (journal opening shared) = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Selecting only the first key explains the rest as outside spending.
-- Repeating a key would charge its spend twice, so the joint theorem
-- explicitly rules out this input.
example : ¬ JointBudget.Excess [0] 7 0 opening shared limits books ∧
    ¬ [0,0].Nodup := by
  constructor
  · change ¬ (2 * unit + unit + unit < 2 * unit + 2 * unit)
    decide
  · decide

-- With both keys selected, the same history exceeds the release book
-- even though the final balance alone shows no loss.
example : ∃ k ∈ [0,1], JointBudget.ExceptionFor users 7 0 opening shared limits k := by
  have report := JointBudget.checked (entries := [cover,farm]) (by decide +kernel)
    users opening shared sharedMapped sharedTimed
  apply report.2 [0,1] (by decide) 7 0 limits books
  · intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact List.Subset.refl _
  · change 2 * unit + 0 + unit < 2 * unit + 2 * unit
    decide

end MixedExample
"""


class JointBudget(unittest.TestCase):
    def test_refunded_outflows(self):
        build_lean_modules("SoraSwap.JointBudget", "SoraSwap.BrowserFunding")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()

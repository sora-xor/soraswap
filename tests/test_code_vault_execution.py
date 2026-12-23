# SPDX-License-Identifier: Apache-2.0
"""Executable VaultManager word paths, packet order and fail-closed machine guards."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_vault_image import _table, _vault, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeVaultSpec
open SoraSwap CodeVaultBlocks CodeVaultMachine CodeVaultSpec
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def asset : Event → Bool
  | .payment .. | .write .. => true
  | _ => false
def effects (p : Path) := (execute known p).map (fun r => r.log.filter asset)
def outcome (p : Path) := (execute known p).map Result.final
"""


class VaultExecutionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeVaultSpec")

    def test_all_paths_and_first_failed_guard(self):
        check_bundle(MODEL + f"def manager : CodeImage.File := {_vault(_table(), _words())}\n" + """
example : casesToCheck.length = 35 ∧ casesToCheck.Nodup := by decide +kernel
#guard casesToCheck.all fun p => interpret manager p == some (spec p)
#guard (casesToCheck.filter fun p => outcome p == some .returned).length == 9
#guard casesToCheck.all fun p => match execute known p with
  | some ⟨.aborted table _, log⟩ =>
    table == 2 && log.getLast? == some (.publish (.lit 2)) && !(log.any asset)
  | some ⟨.returned, log⟩ => log.any asset
  | none => false
-- Check independent abort codes, including missing configuration on both status paths.
def guards : List (Path × Nat) :=
  [(.noVault true,4),(.noVault false,4),(.zero false,8),(.duplicate,12),(.zero true,13),
   (.insufficient,15),(.unknown,16),(.wrongOwner,17),(.closed,18),(.early,19),(.self,25),
   (.badPrecision true,27),(.badPrecision false,27),(.noBinding false,16),(.noBinding true,16)]
def incomplete : List Path :=
  [.noUnderlying,.noShare,.noCustody,.noBacking,.noDefinition,.noShareToBurn false,
   .noShareToBurn true,.noPayout false,.noPayout true,.noSource false,.noSource true]
#guard guards.all fun (p,n) => outcome p == some (.aborted 2 n)
#guard incomplete.all fun p => outcome p == some (.aborted 2 20)
#guard execute known .unknown == some ⟨.aborted 2 16,[.lookup (key 7 .rid),.publish (.lit 2)]⟩
#guard execute known .duplicate == some ⟨.aborted 2 12,
    [.lookup (key 1),.lookup (key 7 .rid),.publish (.lit 2)]⟩
""", ROOT / "formal")

    def test_wallet_operands_and_index_publication(self):
        check_bundle(MODEL + """
#guard effects .deposit == some [
    .payment 951 44 [.authority,.field 18,.field 16,.qty,.raw 0],
    .payment 967 34 [.authority,.field 32,.qty],amount 33 0x10143,amount 34 0x10143]
#guard [false,true].all fun b => effects (.claim b) == some [
    .payment 434 44 [.field 18,.authority,.field 16,.field 14,.raw 0],
    amount 19 0x10144 (.field 14) (.field 13),.write (key 9 .rid) (.encoded 10 (.lit 20))]
def writes (delay : Cell) : List Event :=
  [.payment 2419 35 [.authority,.field 32,.qty],
   amount 34 0x10144,amount 33 0x10144,amount 19 0x10143,
   .write (key 7 .rid) (.encoded 8 .authority),.write (key 13 .rid) (.encoded 0 .vault),
   .write (key 14 .rid) (.encoded 15 .qty),
   .write (key 12 .rid) (.encoded 10 (.calc 0x10105 .slot delay)),
   .write (key 9 .rid) (.encoded 10 (.lit 11)),
   .write (.lit 35) (.encoded 10 (.calc 0x10105 (.field 35) (.lit 11))),
   .write (.key 39 (.encoded 10 (.field 35))) (.encoded 0 .rid)]
#guard [false,true].all fun b =>
  effects (.request b .sync) == some (writes (.lit 22)) &&
  effects (.request b .defaultOne) == some (writes (.lit 11)) &&
  effects (.request b .configured) == some (writes (.field 41))
-- A ready claim bypasses the height lookup. A waiting claim must test it.
#guard (execute known (.claim true)).map (fun r => r.log.contains (.lookup (key 12 .rid))) == some false
#guard (execute known (.claim false)).map (fun r => r.log.contains (.lookup (key 12 .rid))) == some true
""", ROOT / "formal")

    def test_mutated_code_executes_independently_of_the_spec(self):
        check_bundle(MODEL + """
def editDeposit (pc word : Nat) := {known with deposit := known.deposit.set (pc-765) word}
def editRequest (pc word : Nat) := {known with request := known.request.set (pc-2197) word}
-- Replacing the mint by a burn still returns. Inspect the changed packet.
#guard (execute (editDeposit 967 0x60000023) .deposit).map (fun r =>
    (r.final,r.log.filter asset)) == some (.returned,[
    .payment 951 44 [.authority,.field 18,.field 16,.qty,.raw 0],
    .payment 967 35 [.authority,.field 32,.qty],amount 33 0x10143,amount 34 0x10143])
#guard execute (editRequest 2652 0x341c0014) (.request true .configured) !=
    some (spec (.request true .configured))
#guard (execute (editRequest 2652 0x341c0014) (.request true .configured)).map
    (fun r => r.log.contains (.write (key 9 .rid) (.encoded 10 (.lit 20)))) == some true
-- Alter the return frame, call target, rounding operand, index schema and abort code.
#guard (execute (editDeposit 1083 0x30021f30) .deposit).isNone
#guard (execute (editDeposit 792 0x4601fce8) .deposit).isNone
#guard (execute (editRequest 2357 0x340b002e) (.request true .sync)).isNone
#guard (execute (editRequest 2682 0x340a0000) (.request false .sync)).isNone
#guard (execute {known with claim := known.claim.set (74-42) 0x20170011} .unknown).map
    Result.final == some (.aborted 2 17)
#guard (execute {known with abort := known.abort.set 2 0x200d0001} .unknown).isNone
#guard (execute {known with abort := []} .deposit) == some (spec .deposit)
#guard (execute {known with abort := []} .self).isNone
#guard (run known .deposit 2 (initial .deposit)).isNone
""", ROOT / "formal")

    def test_memory_services_and_unsupported_operands(self):
        check_bundle(MODEL + """
def base := initial .request
def p : Path := .request true .configured
def regs (a b c : Cell) := ((base.put 10 a).put 11 b).put 12 c
example : read p base (.ptr 640) 8 = some .rid ∧ read p base (.ptr 640) 16 = some .qty ∧
    read p base (.ptr 640) 24 = none ∧ read p base (.ptr 640) 1 = none ∧
    read p base (.ptr 320) 0 = none ∧ read p base (.tuple 7) 0 = none ∧
    read .noDefinition base .definition 0 = some (.raw 0) ∧
    read p base .definition 48 = some .scaleBox ∧ read p base .scaleBox 8 = some .scale ∧
    read (.request false .configured) base .scaleBox 8 = none := by decide +kernel
example : (store base (.ptr 512) 248 .qty).isSome ∧
    (store base (.ptr 512) 0 .qty).isNone ∧ (store base (.ptr 640) 0 .qty).isNone ∧
    (store base (.ptr 704) 0 .missing).isNone ∧ (store base (.ptr 768) 0 .qty).isNone ∧
    (store base (.ptr 320) 1 .qty).isNone := by decide +kernel
example : target (.key 39 (.encoded 0 .rid)) = none ∧ target (.lit 35) = some 35 ∧
    target (key 35) = none ∧ schema 99 = none ∧
    comparison p 0x1014a (.rounded (.lit 46)) .qty = none ∧
    comparison p 0x1014f .qty (.field 34) = none ∧ comparison p 0 .qty .qty = none :=
  by decide +kernel
example : (service p (regs (.lit 10) (.blob 7) .unused) 0x62010036).isNone ∧
    (service p (regs (.lit 35) (.encoded 0 .rid) .unused) 0x60000051).isNone ∧
    (service p (regs (.lit 0) (.ptr 640) (.raw 1)) 0x62010035).isNone ∧
    (service p (regs .qty .qty (.raw 1)) 0x62010143).isNone ∧
    (service p (regs .missing .qty .qty) 0x600000e0).isNone ∧
    (service p base 0x600000ff).isNone := by decide +kernel
example : (step p base 0xff000000).isNone ∧ (step p base 0x350b00ff).isNone ∧
    (step p base 0x46010001).isNone ∧ (step p base 0x46020001).isNone ∧
    (step p base 0x40000080).isNone ∧ (step p base 0x48000100).isNone := by decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

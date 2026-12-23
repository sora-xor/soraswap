# SPDX-License-Identifier: Apache-2.0
"""VaultManager compiled postings, atomic refusal, history and shared-vault selection."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_vault_image import _table, _vault, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeVaultShared
import SoraSwap.CodeVaultHistory
open SoraSwap
open CodeVaultIndex (Book)
open CodeVaultSelect (Encoding Accurate)
open CodeVaultPost (stage settle)
open CodeVaultSpec (spec)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def cfg : Vault.Config 3 := ⟨10,30,by decide,1,2,true,28⟩
def z : Encoding := ⟨true,.configured⟩
def till : Ledger.State 3 :=
  ⟨fun _ => .unlimited,fun a => if a = 10 then 40 else 0,
   fun a i => if a = 10 ∧ i = 0 then 40 else 0⟩
def grant : Ledger.Admit 3 := fun _ _ => true
def noMint : Ledger.Admit 3 := fun _ o => o.asset == 10
def blank : Book 3 4 := ⟨Vault.initial cfg till 7,CodeVaultIndex.empty⟩
def cash := CodeVaultIndex.commit cfg grant blank 0 (.deposit 30)
def opened := CodeVaultIndex.commit cfg grant cash 0 (.request 2 10)
def mature := {opened with state := {opened.state with slot := 8}}
def due : CodeVaultLifecycle.Schedule := ⟨true,2,16,8,1,0,0⟩
def ready := (CodeVaultLifecycle.tick mature due).1
def paid := CodeVaultIndex.commit cfg grant ready 0 (.claim 2)
theorem layout (s : Vault.State 3 4) : Accurate z cfg s := by
  constructor <;> simp [z,cfg,CodeVaultSelect.effective]
"""


class VaultCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeVaultShared", "SoraSwap.CodeVaultHistory")

    def test_shared_vault_uses_recorded_binding(self):
        check_bundle(MODEL + f"def manager : CodeImage.File := {_vault(_table(), _words())}\n" + """
open CodeVaultShared (target execute commit)
def configs (k : Fin 2) : Vault.Config 3 :=
  if k = 0 then cfg else ⟨10,31,by decide,2,1,true,28⟩
def start : CodeVaultDirectory.Directory 3 4 2 := CodeVaultDirectory.initial configs till 7
def fund := commit manager z configs grant start 1 0 (.deposit 20)
def burned := commit manager z configs grant fund 1 0 (.request 3 7)
def waiting := {burned with slot := 8}
def released := commit manager z configs grant waiting 0 0 (.claim 3)
#guard fund.ledger.balance 10 2 == 20 && fund.ledger.balance 31 0 == 20
#guard (fund.totals 1).assets == 20 && (fund.totals 0).shares == 0
#guard burned.index.byIndex 1 == some 3 && burned.index.next == 2
#guard target waiting 0 (.claim 3) == 1 && target waiting 0 (.request 3 1) == 0
#guard (execute manager z configs grant burned 0 0 (.claim 3)).isNone
#guard (execute manager z configs grant waiting 1 2 (.claim 3)).isNone
#guard (execute manager z configs grant waiting 0 0 (.claim 0)).isNone
#guard (execute manager z configs grant waiting 0 0 (.request 3 1)).isNone
#guard released.ledger.balance 10 0 == 27 && released.ledger.balance 10 2 == 13
#guard released.ledger.balance 10 1 == 0 && released.ledger.balance 31 0 == 13
#guard (released.totals 1).pending == 0 && (released.totals 1).shares == 13
#guard released.status 3 == .paid && (execute manager z configs grant released 1 0 (.claim 3)).isNone
-- A nonzero deposit into the first vault leaves the second vault's records untouched.
example {x} (ok : CodeVaultImage.Checked x) :
    commit x.file z configs grant start 0 0 (.deposit 10) =
      CodeVaultDirectory.commit configs grant start 0 0 (.deposit 10) :=
  CodeVaultShared.committed ok (layout _)
""", ROOT / "formal")

    def test_packet_and_publication_malformations(self):
        check_bundle(MODEL + """
open CodeVaultMachine (Result Event)
open CodeVaultSpec (key amount)
def bad (e : Event) : Result := {spec .deposit with log := (spec .deposit).log.set 13 e}
def missingField : Result := {spec .deposit with log := (spec .deposit).log.dropLast}
def wrongField : Result := {spec .deposit with
  log := (spec .deposit).log.dropLast ++ [amount 33 0x10143]}
def wrongStatus : Result := {spec (.claim true) with
  log := (spec (.claim true)).log.dropLast ++ [.write (key 9 .rid) (.encoded 10 (.lit 11))]}
def wrongIndex : Result := {spec (.request true .configured) with
  log := (spec (.request true .configured)).log.dropLast ++
    [.write (.key 39 (.encoded 0 (.field 35))) (.encoded 0 .rid)]}
example : stage cfg blank 0 (.deposit 30) (spec .deposit) =
    CodeVaultBatch.expected cfg blank 0 (.deposit 30) := rfl
example : (stage cfg blank 0 (.deposit 30) (spec .deposit)).bind (settle grant blank) =
    some (.deposit 0 30,cash) := rfl
example : stage cfg blank 0 (.deposit 30)
    (bad (.payment 951 44 [.authority,.field 18,.field 16,.qty,.raw 1])) = none := rfl
example : stage cfg blank 0 (.deposit 30)
    (bad (.payment 951 44 [.authority,.field 18,.field 7,.qty,.raw 0])) = none := rfl
example : stage cfg blank 0 (.deposit 30)
    (bad (.payment 951 44 [.authority,.field 18,.field 16,.qty])) = none := rfl
example : stage cfg blank 0 (.deposit 30) missingField = none := rfl
example : stage cfg blank 0 (.deposit 30) wrongField = none := rfl
example : stage cfg ready 0 (.claim 2) wrongStatus = none := rfl
example : stage cfg cash 0 (.request 2 10) wrongIndex = none := rfl
example : stage cfg ready 1 (.claim 2) (spec .wrongOwner) = none := rfl
example : (stage cfg ready 0 (.claim 2) (spec (.claim true))).bind (settle grant ready) =
    some (.claim 0 2 10,paid) := rfl
""", ROOT / "formal")

    def test_second_leg_denial_rolls_back_all_fields(self):
        check_bundle(MODEL + """
open CodeVaultCommit (execute commit)
def attempted := CodeVaultPost.deposit cfg blank 0 30
def mid := Ledger.commit noMint till [⟨10,.transfer 0 1 30⟩]
example : Ledger.step noMint till ⟨10,.transfer 0 1 30⟩ = some mid := rfl
example : mid.balance 10 0 = 10 ∧ mid.balance 10 1 = 30 := by decide +kernel
example : Ledger.step noMint mid ⟨30,.mint 0 30⟩ = none := rfl
example : settle noMint blank attempted = none := rfl
example {x} (ok : CodeVaultImage.Checked x) :
    CodeVaultBatch.preview x.file z cfg blank 0 (.deposit 30) = some attempted ∧
    execute x.file z cfg noMint blank 0 (.deposit 30) = none ∧
    commit x.file z cfg noMint blank 0 (.deposit 30) = blank := by
  have denied : execute x.file z cfg noMint blank 0 (.deposit 30) = none := by
    rw [CodeVaultCommit.posted ok (layout _)]
    rfl
  exact ⟨CodeVaultBatch.exact_proposal ok (layout _),denied,
    (CodeVaultCommit.rejected ok (layout _) denied).1⟩
example {x} (ok : CodeVaultImage.Checked x) :
    execute x.file z cfg grant ready 1 (.claim 2) = none ∧
    commit x.file z cfg grant ready 1 (.claim 2) = ready := by
  rw [CodeVaultCommit.posted ok (layout _),CodeVaultCommit.committed ok (layout _)]
  exact ⟨rfl,rfl⟩
""", ROOT / "formal")

    def test_checked_history_through_tick_and_claim(self):
        check_bundle(MODEL + """
open CodeVaultHistory (History)
open CodeVaultCommit (execute)
theorem funded : VaultRelease.Valid cfg blank.state := by
  have backed : Ledger.Backed till := by
    intro a
    by_cases h : a = 10 <;> simp [till, h] <;> decide +kernel
  exact VaultRelease.Valid.initial backed rfl 7
theorem prefixRun {x} (ok : CodeVaultImage.Checked x) : History x cfg blank cash := by
  have h : History x cfg blank (CodeVaultCommit.commit x.file z cfg grant blank 0 (.deposit 30)) :=
    (History.start blank).attempt (layout _) grant 0 (.deposit 30)
  rw [CodeVaultCommit.committed ok (layout _)] at h
  exact h
theorem scanRun (x : CodePolicy.Loaded) : History x cfg opened ready :=
  ((History.start opened).outside (.advance 8)
    (Vault.Step.advance (auth := grant) opened.state 8 (by decide +kernel))).scan due
example {x} (ok : CodeVaultImage.Checked x) (auth : Ledger.Admit 3) (who : Fin 3) :
    ready.state.request 2 = some ⟨0,10,8⟩ ∧ ready.index.byIndex 1 = some 2 ∧
    execute x.file z cfg auth paid who (.claim 2) = none := by
  obtain ⟨dense,valid⟩ := CodeVaultHistory.invariant ok (prefixRun ok)
    (CodeVaultIndex.initial_valid cfg till 7) funded
  have openedOK : execute x.file z cfg grant cash 0 (.request 2 10) =
      some (.request 0 2 10,opened) := by rw [CodeVaultCommit.posted ok (layout _)]; rfl
  have claimed : execute x.file z cfg grant ready 0 (.claim 2) =
      some (.claim 0 2 10,paid) := by rw [CodeVaultCommit.posted ok (layout _)]; rfl
  obtain ⟨_,row,terms,_,_⟩ :=
    CodeVaultHistory.fixed ok (layout _) dense valid openedOK (scanRun x)
  have step := (CodeVaultCommit.correspondence ok (layout _)).mp openedOK
  have current := (valid.step step.2.1).later ((scanRun x).later ok).accounted
  exact ⟨terms,row,(CodeVaultHistory.once ok (layout _) current claimed (.start _)
    (layout _) auth who).1⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

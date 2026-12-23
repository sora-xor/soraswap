# SPDX-License-Identifier: Apache-2.0
"""Kernel tests for C10 principal register decoding and queued definition lookup."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


MODEL = """
import Lean
import SoraSwap.CodeC10HostFrame
open SoraSwap CodeC10HostFrame CodeC10Queue
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option Elab.async false

deriving instance DecidableEq for Ledger.Action
deriving instance DecidableEq for Ledger.Op
deriving instance DecidableEq for CodeC10HostFrame.Request

def units := 125 * 10^26

-- Synthetic public pointer table. Pointer 107 contains dataspace ID 0.
-- Pointer 0 has no entry. The transfer decoder treats it as omitted.
def payload (w : Word) : Option (Value 3) :=
  match w.toNat with
  | 101 => some (.account 0)
  | 102 => some (.account 2)
  | 103 => some (.asset 42)
  | 104 => some (.amount units)
  | 105 => some (.blob "SALE")
  | 106 => some (.domain "pool")
  | 107 => some (.dataspace 0)
  | 108 => some (.dataspace 17)
  | 109 => some (.blob "OTHER")
  | _ => none

def publicArgs : Decoder 3 := ⟨fun _ => true,payload⟩
def exceptReg (i : Nat) : Decoder 3 := ⟨fun j => i != j,payload⟩
def regs (a b c d e : Word) : Bank
  | 10 => a
  | 11 => b
  | 12 => c
  | 13 => d
  | 14 => e
  | _ => 0

def registration := regs 103 105 29 1 106
def credit := regs 102 103 104 0 0
def debit := regs 101 103 104 0 0
def send (space : Word) := regs 101 102 103 104 space
"""


class HostFrame(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10HostFrame")

    def test_typed_registers(self):
        source = MODEL + """
theorem principal :
    decode publicArgs 0x20 registration = some ⟨⟨42,.registerOnce⟩,some "pool",none⟩ ∧
    decode publicArgs 0x22 credit = some ⟨⟨42,.mint 2 units⟩,none,none⟩ ∧
    decode publicArgs 0x23 debit = some ⟨⟨42,.burn 0 units⟩,none,none⟩ ∧
    decode publicArgs 0x2c (send 0) = some ⟨⟨42,.transfer 0 2 units⟩,none,none⟩ ∧
    decode publicArgs 0x2c (send 107) = some ⟨⟨42,.transfer 0 2 units⟩,none,some 0⟩ ∧
    decode publicArgs 0x2c (send 108) = some ⟨⟨42,.transfer 0 2 units⟩,none,some 17⟩ ∧
    decode publicArgs 0x21 registration = none := by decide +kernel

-- The fixed SoraSwap profile requires SALE, fractional(28), Once and
-- a typed home domain. Other native registration profiles are excluded.
theorem invalidRegistration :
    decode publicArgs 0x20 (regs 103 109 29 1 106) = none ∧
    decode publicArgs 0x20 (regs 103 105 28 1 106) = none ∧
    decode publicArgs 0x20 (regs 103 105 29 0 106) = none ∧
    decode publicArgs 0x20 (regs 103 106 29 1 106) = none ∧
    decode publicArgs 0x20 (regs 103 105 29 1 107) = none ∧
    decode publicArgs 0x20 (regs 103 105 29 1 0) = none := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,wrongDomain rfl⟩

theorem wrongType :
    decode publicArgs 0x22 (regs 103 102 104 0 0) = none ∧
    decode publicArgs 0x23 (regs 101 103 105 0 0) = none ∧
    decode publicArgs 0x2c (send 106) = none ∧
    decode publicArgs 0x2c (send 999) = none ∧
    decode publicArgs 0x2c (regs 101 102 103 103 0) = none := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    wrongQuantity rfl⟩

-- A transfer still reads the public r14 register when its value is zero.
-- Mint and burn do not require visibility of the unused r13 and r14.
theorem visibility :
    (∀ i ∈ [10,11,12,13,14], decode (exceptReg i) 0x20 registration = none ∧
      decode (exceptReg i) 0x2c (send 0) = none) ∧
    (∀ i ∈ [10,11,12], decode (exceptReg i) 0x22 credit = none ∧
      decode (exceptReg i) 0x23 debit = none) ∧
    (∀ i ∈ [13,14], decode (exceptReg i) 0x22 credit = decode publicArgs 0x22 credit ∧
      decode (exceptReg i) 0x23 debit = decode publicArgs 0x23 debit) := by decide +kernel

def labels (w : Word) : String :=
  match w.toNat with
  | 101 => "Ada"
  | 102 => "Bo"
  | 103 => "unit"
  | 104 => "1.25"
  | 105 => "SALE"
  | 106 => "pool"
  | 29 => "29"
  | 1 => "1"
  | _ => ""

def reader : CodePublicFrame.Reader 3 :=
  ⟨fun a => if a = "unit" then some 42 else none,
   fun x => if x = "Ada" then some 0 else if x = "Bo" then some 2 else none⟩

-- The bridge from a public projection to typed words only needs a card
-- kind and a view. Keep the rest of the event completely arbitrary.
def sample (e : CodeC10Events.Event Word String) (op : AssetAccess.Op) :=
  {e with card := {e.card with op := op},machine := {e.machine with view := labels}}

theorem projected (e : CodeC10Events.Event Word String) :
    decode publicArgs 0x20 registration =
      some (expected (viewed (sample e .register) registration) ⟨42,.registerOnce⟩) ∧
    decode publicArgs 0x22 credit =
      some (expected (viewed (sample e .mint) credit) ⟨42,.mint 2 units⟩) ∧
    decode publicArgs 0x23 debit =
      some (expected (viewed (sample e .burn) debit) ⟨42,.burn 0 units⟩) ∧
    decode publicArgs 0x2c (send 0) =
      some (expected (viewed (sample e .transfer) (send 0)) ⟨42,.transfer 0 2 units⟩) := by
  have amount : some units = AssetNumber.quantity "1.25" := by decide +kernel
  refine ⟨decoded (d := publicArgs) (r := reader) (e := sample e .register) (b := registration)
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl⟩ rfl ?_,
    decoded (d := publicArgs) (r := reader) (e := sample e .mint) (b := credit)
      trivial ⟨rfl,rfl,amount⟩ rfl ?_,
    decoded (d := publicArgs) (r := reader) (e := sample e .burn) (b := debit)
      trivial ⟨rfl,rfl,amount⟩ rfl ?_,
    decoded (d := publicArgs) (r := reader) (e := sample e .transfer) (b := send 0)
      rfl ⟨rfl,rfl,rfl,amount⟩ rfl ?_⟩
  all_goals simp only [sample,viewed]; decide +kernel
"""
        names = ("principal", "invalidRegistration", "wrongType", "visibility", "projected")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_queue_lookup(self):
        source = MODEL + """
inductive Item where
  | define (a : Ledger.Asset) (policy : Policy)
  | remove (a : Ledger.Asset)
  | other

def update : Change Item
  | .define a kind => some (a,some kind)
  | .remove a => some (a,none)
  | .other => none

def base : Catalog
  | 42 => some .restricted
  | 17 => some .global
  | _ => none

-- An asset definition followed by two unrelated instructions. The child
-- removes it and defines a different asset before one final ordinary item.
def outer := push update (push update (push update empty (.define 42 .global)) .other) .other
def child := push update (push update (push update empty (.remove 42)) (.define 17 .restricted)) .other
def joined := splice outer child
def back := rollback joined outer.items.length
def plain := push update empty .other
def replace42 := push update joined (.define 42 .restricted)

theorem outerOK : Valid update outer := by
  exact pushed (pushed (pushed (initial update) _) _) _

theorem childOK : Valid update child := by
  exact pushed (pushed (pushed (initial update) _) _) _

theorem mixed :
    outer.mark = 1 ∧ outer.items.length = 3 ∧ child.mark = 2 ∧
    joined.mark = 5 ∧ joined.items.length = 6 ∧
    lookup update base outer 42 = some .global ∧ lookup update base joined 42 = none ∧
    lookup update base joined 17 = some .restricted ∧ lookup update base joined 99 = none ∧
    lookup update base replace42 42 = some .restricted ∧
    (splice outer plain).mark = 1 ∧ back.mark = 3 ∧ back.mark ≠ outer.mark := by
  decide +kernel

theorem equivalent (s : Catalog) :
    lookup update s joined = replay update s joined.items ∧
    lookup update s joined = lookup update (lookup update s outer) child ∧
    lookup update s (splice outer plain) = lookup update s outer ∧
    back.items = outer.items ∧ Valid update back ∧ lookup update s back = lookup update s outer := by
  refine ⟨resolves (spliced outerOK childOK),afterSplice outerOK childOK,?_,
    restored outerOK (spliced outerOK childOK) ⟨child.items,rfl⟩⟩
  rw [plain,afterSplice outerOK (pushed (initial update) .other)]
  exact unchanged (e := .other) (initial update) rfl

-- Without a valid marker, taking the prefix can hide the most recent
-- removal. Establish why the replay theorem requires this invariant.
def stale : Queue Item := {joined with mark := 1}
theorem missedRemoval :
    ¬ Valid update stale ∧ lookup update base stale 42 = some .global ∧
    replay update base stale.items 42 = none := by
  refine ⟨fun valid => ?_,by decide +kernel,by decide +kernel⟩
  have falseHit := valid.2 (.remove 42) (by simp [stale,joined,splice,outer,push,empty,child])
  contradiction

def resolve (query : Option Catalog) (q : Queue Item) (pointer : Word) := do
  let request ← decode publicArgs 0x2c (send pointer)
  transfer update query q request.op.asset request.dataspace

theorem policies :
    resolve (some base) empty 0 = none ∧
    resolve (some base) empty 107 = some (.dataspace 0) ∧
    resolve (some base) empty 108 = some (.dataspace 17) ∧
    resolve (some base) outer 0 = some .global ∧
    resolve (some base) outer 108 = some .global ∧
    resolve none outer 0 = none ∧
    resolve (some base) joined 107 = none ∧
    resolve (some base) back 0 = some .global ∧
    resolve (some base) replace42 0 = none ∧
    resolve (some base) replace42 107 = some (.dataspace 0) := by decide +kernel
"""
        names = ("outerOK", "childOK", "mixed", "equivalent", "missedRemoval", "policies")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

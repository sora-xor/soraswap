# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for synthetic C10 asset batches and output retention."""
import unittest

from lean_test_support import build_lean_modules
from test_c10_host_frame import MODEL, ROOT, check_bundle, theorem_audit


BATCH = "import SoraSwap.CodeC10HostBatch\n" + MODEL + """
open CodeC10HostQueue CodeC10Retention
deriving instance DecidableEq for CodeC10HostQueue.Instruction
deriving instance DecidableEq for CodeC10HostQueue.Effect
deriving instance DecidableEq for CodeC10Queue.Queue
deriving instance DecidableEq for CodeC10HostQueue.State

def start : State 3 := ⟨empty,⟨⟨0,0⟩,false⟩⟩
def fresh : Catalog := fun _ => none
def restrictedCatalog : Catalog := fun a => if a = 42 then some .restricted else none
def contractOrigin : Origin := ⟨7,some ⟨91,17⟩,some 473⟩
def senderOrigin : Origin := ⟨8,none,none⟩
def priced : Pricing 3 :=
  ⟨fun i => match i with
    | .register .. => some 9
    | .mint .. => some 5
    | .move .. => some 7
    | .burn .. => some 3
    | _ => none,
   fun i => match i with
    | .register .. => some 11
    | .mint .. => some 5
    | .move .. => some 9
    | .burn .. => some 3
    | _ => none,
   ⟨4,284⟩⟩

-- Begin at the post-publication registers using the synthetic decoder.
def dispatch (query : Option Catalog) (fees : Pricing 3) (s : State 3)
    (who : Origin) (id : Nat) (b : Bank) := do
  let request ← decode publicArgs id b
  let instruction ← build query s.queued request
  enqueue fees s who instruction

def attemptBatch (fees : Pricing 3) (query : Option Catalog) := do
  let (a,g) ← dispatch query fees start contractOrigin 0x20 registration
  let (b,h) ← dispatch query fees a contractOrigin 0x22 debit
  let (c,i) ← dispatch query fees b senderOrigin 0x2c (send 0)
  let (d,j) ← dispatch query fees c contractOrigin 0x23 credit
  return (d,[g,h,i,j])
"""


EFFECTS = BATCH + """
def activeStamp : Stamp := ⟨91,some ⟨91,17⟩,some 473⟩
def txStamp : Stamp := ⟨8,none,none⟩
def operations : List (Ledger.Op 3) :=
  [⟨42,.registerOnce⟩,⟨42,.mint 0 units⟩,⟨42,.transfer 0 2 units⟩,⟨42,.burn 2 units⟩]
def first : Effect 3 := ⟨activeStamp,.register 42 "pool"⟩
def finalState : State 3 :=
  ⟨⟨[first,⟨activeStamp,.mint 42 0 units⟩,⟨txStamp,.move 42 0 2 units .global⟩,
    ⟨activeStamp,.burn 42 2 units⟩],1⟩,⟨⟨4,284⟩,false⟩⟩
"""


class HostBatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10HostCuts")

    def test_first_refusal(self):
        source = "import SoraSwap.CodeC10HostCuts\n" + BATCH + """
open CodeC10HostCuts

def hiddenCall (e : CodeC10Events.Event Word String) : Input 3 :=
  ⟨e,exceptReg 10,senderOrigin⟩

theorem firstHidden (e : CodeC10Events.Event Word String) (tail : List (Input 3)) :
    First (some fresh) priced start (hiddenCall e :: tail) 0 := by
  have blocked : CodeC10HostFrame.read (exceptReg 10) e = none := hidden rfl
  simp [First,CodeC10HostBatch.run,submit,hiddenCall,blocked]

theorem unchanged (e : CodeC10Events.Event Word String) (tail : List (Input 3)) :
    CodeC10HostBatch.run (some fresh) priced start (hiddenCall e :: tail) = none := by
  exact noRecovery (tail := tail) (xs := [hiddenCall e]) (firstHidden e []).2

theorem unique (e : CodeC10Events.Event Word String) (tail : List (Input 3)) (j : Nat)
    (fail : First (some fresh) priced start (hiddenCall e :: tail) j) : j = 0 := by
  obtain ⟨_,_,_,eq⟩ := failure (unchanged e tail)
  exact (eq j fail).trans (eq 0 (firstHidden e tail)).symm
"""
        names = ("firstHidden", "unchanged", "unique")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_effects(self):
        source = EFFECTS + """
theorem principalBatch :
    attemptBatch priced (some fresh) = some (finalState,[9,5,7,3]) ∧
    stamp contractOrigin = activeStamp ∧ stamp senderOrigin = txStamp ∧
    stamp {senderOrigin with grant := some 12} = ⟨8,none,some 12⟩ ∧
    finalState.queued.items.mapM (fun e => project e.instruction) = some operations := by
  decide +kernel

-- The independent global-effect staging specification must agree on
-- the whole queue, metadata, final meter and order of the gas quotes.
open CodeC10HostBatch (stage ordered)
theorem staged :
    stage (some fresh) priced start finalState.queued.items = attemptBatch priced (some fresh) ∧
    Valid change finalState.queued := by
  have hit : stage (some fresh) priced start finalState.queued.items =
      some (finalState,[9,5,7,3]) := by decide +kernel
  exact ⟨hit.trans principalBatch.1.symm,(ordered hit (initial _)).1⟩

theorem refusedStage :
    stage none priced start finalState.queued.items = none ∧
    stage (some fresh) priced start finalState.queued.items.reverse = none ∧
    stage (some fresh) {priced with limit := ⟨4,283⟩} start finalState.queued.items = none ∧
    stage (some restrictedCatalog) priced start
      [⟨txStamp,.move 42 0 2 units (.dataspace 0)⟩] = none := by decide +kernel

-- Queue admission precedes ledger authorization. Check the projected
-- operations on an empty ledger and separately deny the final burn.
def opening : Ledger.State 3 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def balances (auth : Ledger.Admit 3) (count : Nat) := do
  let (s,_) ← attemptBatch priced (some fresh)
  let ops ← s.queued.items.mapM (fun (e : Effect 3) => project e.instruction)
  let t ← Ledger.run auth opening (ops.take count)
  return (t.policy 42,t.supply 42,t.balance 42 0,t.balance 42 2)
def allOps : Ledger.Admit 3 := fun _ _ => true

theorem posted :
    balances allOps 1 = some (.once,0,0,0) ∧
    balances allOps 2 = some (.closed,units,units,0) ∧
    balances allOps 3 = some (.closed,units,0,units) ∧
    balances allOps 4 = some (.closed,0,0,0) ∧
    balances (fun _ o => decide (o.action ≠ .burn 2 units)) 4 = none := by decide +kernel

def afterRegister : State 3 := ⟨⟨[first],1⟩,⟨⟨1,75⟩,false⟩⟩
def deletion : Effect 3 := ⟨txStamp,.remove 42⟩
def removed := push change afterRegister.queued deletion
def moved : Ledger.Op 3 := ⟨42,.transfer 0 2 units⟩

theorem sequence :
    Valid change afterRegister.queued ∧
    Valid change removed ∧
    lookup change fresh (rollback removed 1) = lookup change fresh afterRegister.queued := by
  have accepted : enqueue priced start contractOrigin (.register 42 "pool") =
      some (afterRegister,9) := by decide +kernel
  have ready := (appended accepted (initial _)).1
  have next := pushed ready deletion
  exact ⟨ready,next,(restored ready next ⟨[deletion],rfl⟩).2.2⟩

theorem lookupPolicy :
    allowed (world (some fresh) start.queued) moved = false ∧
    allowed (world (some fresh) afterRegister.queued) moved = true ∧
    allowed (world (some fresh) removed) moved = false ∧
    build (some fresh) removed ⟨moved,none,none⟩ = none ∧
    build (some fresh) (rollback removed 1) ⟨moved,none,none⟩ =
      some (.move 42 0 2 units .global) ∧
    build none afterRegister.queued ⟨moved,none,none⟩ = none ∧
    build none empty (n := 3) ⟨⟨42,.registerOnce⟩,none,none⟩ = none ∧
    attemptBatch priced none = none := by decide +kernel

-- Explicit restricted scope is retained and cannot be projected into a
-- global ledger operation. A zero pointer means no scope was supplied.
theorem restrictedTransfer :
    dispatch (some restrictedCatalog) priced start senderOrigin 0x2c (send 0) = none ∧
    dispatch (some restrictedCatalog) priced start senderOrigin 0x2c (send 107) =
      some (⟨⟨[⟨txStamp,.move 42 0 2 units (.dataspace 0)⟩],0⟩,⟨⟨1,73⟩,false⟩⟩,7) ∧
    project (n := 3) (.move 42 0 2 units (.dataspace 0)) = none ∧
    allowed (world (some restrictedCatalog) start.queued) moved = false := by decide +kernel
"""
        names = ("principalBatch", "staged", "refusedStage", "posted", "sequence", "lookupPolicy",
                 "restrictedTransfer")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_retention(self):
        source = BATCH + """
def paid := [some 11,some 5,some 9,some 3]
def near : Status := ⟨⟨3,217⟩,false⟩
def blocked := attempt priced.limit near (some 4)
def burn : Instruction 3 := .burn 42 2 units

theorem exactCost :
    cost start.meter.used [11,5,9,3] = ⟨4,284⟩ ∧
    run priced.limit start.meter paid = ⟨⟨4,284⟩,false⟩ ∧
    run ⟨4,283⟩ start.meter paid = ⟨⟨3,217⟩,true⟩ ∧
    run ⟨3,284⟩ start.meter paid = ⟨⟨3,217⟩,true⟩ ∧
    attemptBatch {priced with limit := ⟨4,283⟩} (some fresh) = none ∧
    attemptBatch {priced with limit := ⟨3,284⟩} (some fresh) = none := by
  refine ⟨rfl,?_,by decide +kernel⟩
  exact allows (s := start.meter) (widths := [11,5,9,3])
    ⟨by decide,by decide⟩ rfl ⟨by decide,by decide⟩

theorem fixedOverhead :
    reserve ⟨1,64⟩ ⟨0,0⟩ 0 = some ⟨1,64⟩ ∧
    reserve ⟨1,63⟩ ⟨0,0⟩ 0 = none ∧ reserve ⟨1,64⟩ ⟨0,0⟩ 1 = none ∧
    reserve ⟨1,65⟩ ⟨0,0⟩ 1 = some ⟨1,65⟩ ∧
    reserve ⟨0,999⟩ ⟨0,0⟩ 0 = none := by decide +kernel

theorem refusal :
    blocked = ⟨near.used,true⟩ ∧
    run priced.limit near [none,some 3] = blocked ∧
    run priced.limit near [some 4,some 0] = blocked ∧
    enqueue priced ⟨empty,blocked⟩ senderOrigin burn = none ∧
    enqueue {priced with gas := fun _ => none} start senderOrigin burn = none ∧
    enqueue {priced with size := fun _ => none} start senderOrigin burn = none ∧
    (enqueue priced ⟨empty,near⟩ senderOrigin burn).map Prod.snd = some 3 := by
  decide +kernel

theorem sticky (limit : Counts) (measure : Option Nat) :
    attempt limit blocked measure = blocked ∧ blocked.used = near.used ∧
    enqueue {priced with limit := limit,size := fun _ => measure}
      ⟨empty,blocked⟩ contractOrigin burn = none := by
  have closed : blocked.refused = true := by decide +kernel
  refine ⟨latched closed,denied closed,?_⟩
  simp [enqueue,latched closed,closed,guard]

-- At the maximum u64 limits the counters saturate. This is precisely
-- outside the strict Below premise of the unsaturated budget theorem.
def full : Counts := ⟨maximum,maximum⟩
theorem saturation :
    maximum = 18446744073709551615 ∧
    reserve full ⟨0,0⟩ (maximum-64) = some ⟨1,maximum⟩ ∧
    reserve full ⟨0,0⟩ (maximum-63) = none ∧
    reserve full full 0 = some full ∧ reserve full full 1 = none ∧
    add full 0 ≠ full ∧
    reserve ⟨maximum-1,maximum⟩ ⟨maximum-1,maximum⟩ 0 = none ∧
    reserve ⟨maximum,maximum-1⟩ ⟨maximum,maximum-1⟩ 0 = none := by decide +kernel
"""
        names = ("exactCost", "fixedOverhead", "refusal", "sticky", "saturation")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_limits_and_public_description(self):
        source = "import SoraSwap.CodeC10HostPrivacy\n" + EFFECTS + """
open CodeC10HostBatch (stage place)
open CodeC10HostLimits (widths quotes permitted finish suffix)
open CodeC10HostPrivacy (describe stamps)

-- Begin with an unrelated retained row so the suffix and aggregate
-- counters cannot silently include or discard the opening queue.
def pending : State 3 := ⟨⟨[⟨txStamp,.other 99⟩],0⟩,⟨⟨1,69⟩,false⟩⟩
def exactPrice := {priced with limit := ⟨5,353⟩}
def short := {priced with limit := ⟨5,352⟩}
def unpriced := {exactPrice with gas := fun i => match i with
  | .burn .. => none
  | _ => priced.gas i}
def rows := finalState.queued.items
def beforeLast := finish exactPrice pending (rows.take 3)
def lastRow : Effect 3 := ⟨activeStamp,.burn 42 2 units⟩
def completed := finish exactPrice pending rows

theorem forwardPolicy :
    permitted (world (some fresh) pending.queued) rows ∧
    ¬ permitted (world (some fresh) pending.queued) rows.tail := by
  constructor
  · exact ⟨⟨⟨42,.registerOnce⟩,rfl,rfl⟩,⟨⟨42,.mint 0 units⟩,rfl,rfl⟩,
      ⟨⟨42,.transfer 0 2 units⟩,rfl,rfl⟩,⟨⟨42,.burn 2 units⟩,rfl,rfl⟩,trivial⟩
  · intro missing
    obtain ⟨o,hit,enabled⟩ := missing.2.1
    change some (⟨42,.transfer 0 2 units⟩ : Ledger.Op 3) = some o at hit
    cases hit
    contradiction

theorem measuredBatch :
    widths exactPrice rows = [some 11,some 5,some 9,some 3] ∧
    quotes exactPrice rows = some [9,5,7,3] ∧
    cost pending.meter.used [11,5,9,3] = exactPrice.limit ∧
    completed.meter = ⟨exactPrice.limit,false⟩ ∧ completed.queued.mark = 2 ∧
    suffix pending completed = rows ∧
    place (some fresh) exactPrice beforeLast lastRow = some (completed,3) := by
  decide +kernel

theorem exactLimit :
    stage (some fresh) exactPrice pending rows = some (completed,[9,5,7,3]) := by
  apply (CodeC10HostLimits.accepted rfl).mpr
  exact ⟨forwardPolicy.1,measuredBatch.2.1,by decide +kernel,rfl⟩

-- The first three items fit both budgets. Losing one byte makes the
-- fourth fail despite full pricing. A missing final quote fails separately.
theorem lastRefusal :
    stage (some fresh) short pending (rows.take 3) = some (beforeLast,[9,5,7]) ∧
    quotes short rows = some [9,5,7,3] ∧ widths short rows = widths exactPrice rows ∧
    place (some fresh) short beforeLast lastRow = none ∧
    (finish short pending rows).meter = ⟨⟨4,286⟩,true⟩ ∧
    stage (some fresh) short pending rows = none ∧
    quotes unpriced rows = none ∧ (finish unpriced pending rows).meter = completed.meter ∧
    stage (some fresh) unpriced pending rows = none := by decide +kernel

def origins (event : CodeC10Events.Event Word String) (d : Decoder 3) (who : Origin) :
    List (Input 3) := [⟨event,d,who⟩,⟨event,d,who⟩,⟨event,d,senderOrigin⟩,⟨event,d,who⟩]
def tags := [activeStamp,activeStamp,txStamp,activeStamp]

-- Stamps use the directly installed subject and grant. Changing sender
-- alone matters only in the absence of an active contract frame.
theorem originVisibility (e f : CodeC10Events.Event Word String) (d : Decoder 3) (sender : Nat) :
    stamps (origins e publicArgs contractOrigin) = tags ∧
    stamps (origins f d {contractOrigin with sender := sender}) = tags ∧
    stamps [Input.mk e d senderOrigin] = [txStamp] ∧
    stamps [Input.mk f d {senderOrigin with sender := sender}] = [⟨sender,none,none⟩] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def tagged (origin : Origin) := [stamp origin,activeStamp,txStamp,activeStamp]
theorem metadata :
    describe tags operations ["pool"] = rows ∧
    rows.filterMap CodeC10HostPrivacy.registration = ["pool"] ∧
    describe tags operations ["other"] ≠ rows ∧
    describe (tagged {contractOrigin with grant := none}) operations ["pool"] ≠ rows ∧
    describe (tagged {contractOrigin with active := some ⟨91,18⟩}) operations ["pool"] ≠ rows ∧
    describe (tags ++ [txStamp]) (operations ++ [⟨43,.registerOnce⟩]) ["pool","reserve"] =
      rows ++ [⟨txStamp,.register 43 "reserve"⟩] := by decide +kernel
"""
        names = ("forwardPolicy", "measuredBatch", "exactLimit", "lastRefusal",
                 "originVisibility", "metadata")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

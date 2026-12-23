# SPDX-License-Identifier: Apache-2.0
"""Execute the conditional escrow image, inspect host effects, and compare the projection."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_image import _escrow, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeEscrowBatch
open SoraSwap
open EscrowExecution (Call Context Result)
open CodeEscrowCommit (execute commit proposal)
open CodeEscrowDecode (inspect parse packets writes edit)
open CodeEscrowSelect (input)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

deriving instance DecidableEq for Escrow.Kind
deriving instance DecidableEq for Escrow.Offer
deriving instance DecidableEq for Escrow.Outcome
deriving instance DecidableEq for Escrow.Receipt
deriving instance DecidableEq for Escrow.Row
deriving instance DecidableEq for Ledger.Action
deriving instance DecidableEq for Ledger.Op

def cfg : Escrow.Config 4 := ⟨1,1,fun _ => 1,by simp⟩
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,
   fun a => if a = 10 then 50 else if a = 11 then 5 else 0,
   fun a i => if a = 10 ∧ i = 0 then 50 else if a = 11 ∧ i = 3 then 5 else 0⟩
def start := EscrowExecution.Projection.initial till
def actor (who : Fin 4) (slot : Nat := 15) : Context 4 :=
  ⟨who,slot,true,none,none,fun _ _ => true⟩
def maker := actor 0 12
def taker := actor 2
def delivered (i : Nat) (code : Int) : Context 4 :=
  {actor 3 with eventId := some i,eventCode := some code}
def offer : Call 4 := .openEscrow 2 10 13 15 42
def observe (s : Escrow.State 4) :=
  ((List.range 8).map s.book,[10,11].map fun coin =>
    (s.ledger.supply coin,(List.finRange 4).map (s.ledger.balance coin)))
def result (x : Result 4) := (observe x.state,x.receipt)
def trace (file : CodeImage.File) (ctx : Context 4) (s : Escrow.State 4) (i : Nat) (op : Call 4) :=
  (input cfg ctx s i op).bind (inspect file)
"""


def _image():
    return MODEL + f"def image : CodeImage.File := {_escrow(_table(), _words())}\n" + """
def held := commit image cfg maker start 4 offer
def matchesModel (ctx : Context 4) (s : Escrow.State 4) (i : Nat) (op : Call 4) :=
  (execute image cfg ctx s i op).map result ==
    (EscrowExecution.Projection.execute .escrow cfg ctx s i op).map result
def refused (ctx : Context 4) (s : Escrow.State 4) (i : Nat) (op : Call 4) :=
  matchesModel ctx s i op && (execute image cfg ctx s i op).isNone &&
    observe (commit image cfg ctx s i op) == observe s
def mutate (pc delta : Nat) :=
  {image with raw := image.raw ^^^ (delta <<< (8*image.offset + 32*pc))}
"""


class EscrowCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowBatch")

    def test_open_terms_return_and_rejected_inputs(self):
        check_bundle(_image() + """
example {x} (ok : CodeEscrowImage.Checked x) (ctx : Context 4) (i : Nat) (op : Call 4) :
    execute x.file cfg ctx start i op =
      EscrowExecution.Projection.execute .escrow cfg ctx start i op :=
  CodeEscrowCommit.posted ok (by simp [CodeEscrowCommit.Local,start,EscrowExecution.Projection.initial])
#guard matchesModel maker start 4 offer
#guard held.book 4 == some ⟨⟨0,10,13,15,.escrow 2 42⟩,12,none⟩
#guard held.ledger.balance 10 0 == 37 && held.ledger.balance 10 1 == 13
#guard (proposal image cfg maker start 4 offer).map (fun p => (p.op,p.result)) ==
  some (some ⟨10,.transfer 0 1 13⟩,none)
#guard trace image maker start 4 offer == some (CodeEscrowSpec.spec (.create (.paid true)))
#guard refused maker held 4 offer && refused (actor 1) start 4 offer
#guard refused {maker with assetOps := false} start 4 offer
#guard [Call.openEscrow 2 10 0 15 42,.openEscrow 2 10 51 15 42,.openEscrow 2 10 13 11 42,
  .openEscrow 2 10 13 (-1) 42,.openEscrow 2 10 13 0 (-1),.openEscrow 2 10 13 0 0,
  .openIntent 10 11 10 3 0 12 0,.fill 3].all (refused maker start 4)
def forever := commit image cfg maker start 4 (.openEscrow 2 10 13 0 42)
#guard (forever.book 4).isSome && refused (actor 3 150) forever 4 .refund
#guard (execute image cfg (actor 2 150) forever 4 (.accept 42)).isSome
""", ROOT / "formal")

    def test_exits_pay_the_stored_beneficiary_once(self):
        check_bundle(_image() + """
def paid (ctx : Context 4) (op : Call 4) (dst : Fin 4) (kind : Escrow.Outcome) :=
  let next := commit image cfg ctx held 4 op
  let receipt := Escrow.Receipt.mk ctx.actor ctx.slot kind
  matchesModel ctx held 4 op &&
    (proposal image cfg ctx held 4 op).map (fun p => (p.op,p.result)) ==
      some (some ⟨10,.transfer 1 dst 13⟩,some 13) &&
    (execute image cfg ctx held 4 op).bind (·.receipt) == some receipt &&
    next.book 4 == some ⟨⟨0,10,13,15,.escrow 2 42⟩,12,some receipt⟩ &&
    next.ledger.balance 10 1 == 0 && next.ledger.balance 10 dst == held.ledger.balance 10 dst + 13 &&
    refused ctx next 4 op && refused maker next 4 offer
#guard paid taker (.accept 42) 2 (.accepted 42 false)
#guard paid (delivered 4 42) .trigger 2 (.accepted 42 true)
#guard paid maker .cancel 0 .cancelled
#guard paid (actor 3 16) .refund 0 .refunded
#guard refused (actor 3) held 4 (.accept 42) && refused taker held 4 .cancel
#guard refused taker held 4 (.accept (-1)) && refused taker held 4 (.accept 0)
#guard refused (actor 2 16) held 4 (.accept 42) && refused taker held 4 .refund
#guard refused (actor 3) start 4 .refund && refused maker start 4 .cancel
#guard refused taker held 4 (.fill 12) && refused {taker with assetOps := false} held 4 (.accept 42)
""", ROOT / "formal")

    def test_trigger_correlates_event_identity_after_inspection(self):
        check_bundle(_image() + """
def both := commit image cfg maker held 5 offer
def event := delivered 5 42
-- The host selects the existing row at 5. The journal expects 4.
#guard trace image event both 4 .trigger ==
  some (CodeEscrowSpec.spec (.take true (.transfer true .paid)))
#guard (trace image event both 4 .trigger).bind parse ==
  some ⟨.accepted true,some (.field 22,.field 14,.field 20,.field 16)⟩
#guard refused event both 4 .trigger
#guard matchesModel event both 5 .trigger && (execute image cfg event both 5 .trigger).isSome
#guard [actor 3,{event with eventCode := none},{event with eventId := none},
  delivered 5 (-1),delivered 5 0,delivered 5 41,delivered 0 42,{event with slot := 16},
  {event with assetOps := false}].all fun ctx => refused ctx both 5 .trigger
-- Direct acceptance reads only its own ID and condition.
#guard (execute image cfg {taker with eventId := some 0,eventCode := some (-1)} both 4
  (.accept 42)).isSome
""", ROOT / "formal")

    def test_provisional_writes_do_not_survive_aborts_or_ledger_rejection(self):
        check_bundle(_image() + """
def denied (ctx : Context 4) := {ctx with auth := fun _ _ => false}
#guard (proposal image cfg (denied maker) start 4 offer).isSome && refused (denied maker) start 4 offer
#guard (proposal image cfg (denied taker) held 4 (.accept 42)).isSome
#guard refused (denied taker) held 4 (.accept 42) && refused (denied maker) held 4 .cancel
#guard refused (denied (actor 3 16)) held 4 .refund && refused (denied (delivered 4 42)) held 4 .trigger
def short := {held with ledger := till}
#guard (proposal image cfg taker short 4 (.accept 42)).isSome && refused taker short 4 (.accept 42)
def self := commit image cfg maker start 4 (.openEscrow 1 10 13 15 42)
def abort := trace image (actor 1) self 4 (.accept 42)
#guard abort == some (CodeEscrowSpec.spec (.take false (.transfer true .self)))
#guard abort.map (fun r => (r.final,writes r.log,packets r.log)) ==
  some (.aborted 10 15,edit (.accepted false),[])
#guard (abort.bind parse).isNone && refused (actor 1) self 4 (.accept 42)
#guard refused (delivered 4 42) self 4 .trigger
-- Zero principal is unreachable by opening. An externally supplied zero
-- row exercises the contract's explicit no-packet completion instead.
def zero := Escrow.write start 4 ⟨⟨0,10,0,15,.escrow 2 42⟩,12,none⟩ till
#guard trace image (denied taker) zero 4 (.accept 42) ==
  some (CodeEscrowSpec.spec (.take false (.transfer true .zero)))
#guard matchesModel (denied taker) zero 4 (.accept 42)
#guard (proposal image cfg (denied taker) zero 4 (.accept 42)).map (fun p => (p.op,p.result)) ==
  some (none,some 0)
#guard (execute image cfg (denied taker) zero 4 (.accept 42)).bind (·.receipt) ==
  some ⟨2,15,.accepted 42 false⟩
""", ROOT / "formal")

    def test_reject_mutated_transfer_instruction_scope_and_argument(self):
        check_bundle(_image() + """
def wrongOp := mutate 1290 1
def wrongScope := mutate 1269 1
def wrongQuantity := mutate 1273 0x100
def bad (file : CodeImage.File) (ctx : Context 4) (s : Escrow.State 4) (op : Call 4) :=
  decide (CodeEscrowBlocks.load file ≠ CodeEscrowBlocks.known) &&
    (proposal file cfg ctx s 4 op).isNone && (execute file cfg ctx s 4 op).isNone &&
    observe (commit file cfg ctx s 4 op) == observe s
#guard (trace wrongOp maker start 4 offer).isNone
#guard (trace wrongScope maker start 4 offer).map (fun r => packets r.log) ==
  some [(1290,44,[.authority,.field 22,.asset,.qty,.raw 1])]
#guard ((trace wrongScope maker start 4 offer).bind parse).isNone
-- This packet has the correct shape, but the quantity register holds an
-- asset cell. Only resolving the packet against the frame detects this.
#guard (trace wrongQuantity taker held 4 (.accept 42)).bind parse ==
  some ⟨.accepted false,some (.field 22,.field 14,.field 20,.field 20)⟩
#guard [wrongOp,wrongScope,wrongQuantity].all fun file =>
  bad file maker start offer && bad file taker held (.accept 42) &&
  bad file (delivered 4 42) held .trigger && bad file maker held .cancel &&
  bad file (actor 3 16) held .refund
""", ROOT / "formal")

    def test_invalid_return_writes_and_extra_packets(self):
        check_bundle(_image() + """
def badReturn := mutate 1624 1
def missingWrite := mutate 1623 (0x51 ^^^ 0xe0)
def wrongStatus := mutate 277 1
def wrongSlot := mutate 292 (19 ^^^ 28)
#guard (trace badReturn maker start 4 offer).map (·.final) == some (.returned [.raw 1])
#guard (trace missingWrite maker start 4 offer).map (fun r => writes r.log) ==
  some ((edit .opened).take 8)
#guard [badReturn,missingWrite].all fun file =>
  ((trace file maker start 4 offer).bind parse).isNone &&
  (execute file cfg maker start 4 offer).isNone &&
  observe (commit file cfg maker start 4 offer) == observe start
#guard [wrongStatus,wrongSlot].all fun file => match trace file taker held 4 (.accept 42) with
  | none => false
  | some r => r.final == .returned [.field 16] && writes r.log != edit (.accepted false) &&
    (parse r).isNone && (execute file cfg taker held 4 (.accept 42)).isNone &&
    observe (commit file cfg taker held 4 (.accept 42)) == observe held
open CodeEscrowMachine (Event)
def extra : Event := .payment 1290 44 [.field 22,.field 14,.field 20,.field 16,.raw 0]
#guard match trace image taker held 4 (.accept 42) with
  | none => false
  | some r => (parse {r with log := r.log ++ [extra]}).isNone &&
    (parse {r with log := r.log.reverse}).isNone &&
    (parse {r with log := r.log ++ [.write (.lit 22) .authority]}).isNone &&
    (parse {r with final := .returned []}).isNone &&
    (parse {r with final := .aborted 10 15}).isNone
""", ROOT / "formal")

    def test_batch_keeps_only_committed_positions_and_replays_the_ledger(self):
        check_bundle(_image() + """
open CodeEscrowHistory (Attempt accepted key replay)
def attempts : List (Attempt 4) :=
  [⟨maker,4,offer⟩,⟨maker,5,offer⟩,⟨maker,6,offer⟩,
   ⟨delivered 5 42,4,.trigger⟩,⟨{taker with auth := fun _ _ => false},4,.accept 42⟩,
   ⟨delivered 5 42,5,.trigger⟩,⟨taker,5,.accept 42⟩,⟨maker,5,.cancel⟩,
   ⟨taker,4,.accept 42⟩,⟨maker,4,offer⟩,⟨actor 3 16,6,.refund⟩,
   ⟨maker,7,offer⟩,⟨maker,7,.cancel⟩,⟨actor 3 16,7,.refund⟩]
def batch := CodeEscrowBatch.run image cfg start attempts
def expected := CodeEscrowHistory.run cfg start attempts
def kept := accepted attempts batch.2
#guard observe batch.1 == observe expected.1 && batch.2 == expected.2
#guard batch.2 == [true,true,true,false,false,true,false,false,true,false,true,true,true,false]
#guard kept.map key == [(4,false),(5,false),(6,false),(5,true),(4,true),(6,true),(7,false),(7,true)]
#guard (replay cfg batch.1 till kept).map (fun l => (List.finRange 4).map (l.balance 10)) ==
  some [24,0,26,0]
#guard refused (delivered 4 42) batch.1 4 .trigger && refused maker batch.1 5 offer
example {x} (ok : CodeEscrowImage.Checked x) (xs : List (Attempt 4)) :
    CodeEscrowBatch.run x.file cfg start xs = CodeEscrowHistory.run cfg start xs :=
  CodeEscrowBatch.history ok (by simp [CodeEscrowHistory.Local,start,EscrowExecution.Projection.initial])
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

# SPDX-License-Identifier: Apache-2.0
"""Bridge listing, settlement, rollback and history through the compiled local methods."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_bridge_image import _bridge, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeBridgeBatch
open SoraSwap
open CodeBridgeSelect (Registration Encoding compact)
open CodeBridgeCommit (preview run execute commit)
open Settlement (Controls Registry Call State initial)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def grant : Ledger.Admit 4 := fun _ _ => true
def deny : Ledger.Admit 4 := fun _ _ => false
def till : Ledger.State 4 :=
  ⟨fun coin => if coin = 20 then .unlimited else .closed,
   fun coin => if coin = 10 then 50 else if coin = 20 then 18 else 0,
   fun coin a => if a ≠ 0 then 0 else if coin = 10 then 50 else if coin = 20 then 18 else 0⟩
def start := initial till
def book : BridgeCustody.Book 4 := ⟨till,fun _ => none⟩
def offer : Registration 4 := ⟨true,1,10,7,0,8,20,81,28⟩
-- Routes 4 and 5 use the same key and vault. Route 6 uses a foreign representation.
def catalog : Registry 4 :=
  ⟨fun r => if r = 6 then 8 else 7,fun k => if k = 8 then 20 else 10,
   fun _ => 1,fun k => if k = 8 then 81 else 0⟩
def controls : Controls 4 := ⟨fun r => 4 ≤ r && r ≤ 6,fun _ => true,fun _ => false,3⟩
def explicit : Encoding := ⟨true,true,true,true,true,true,true⟩
def send (route id q : Nat) : Call 4 := ⟨route,id,q,.send 0 (id+100)⟩
def recv (route id q : Nat) (dst : Fin 4) : Call 4 := ⟨route,id,q,.receive 3 dst⟩
"""


def _image():
    return MODEL + f"def image : CodeImage.File := {_bridge(_table(), _words())}\n"


class BridgeCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeBatch")

    def test_listing_fee_and_book_are_atomic(self):
        check_bundle(_image() + """
def enroll := CodeBridgeListing.execute (n := 4) image
def paid := (enroll grant book offer).getD book
def free := (enroll deny book {offer with fee := 0}).getD book
def exempt := (enroll deny book {offer with caller := 1}).getD book
#guard (CodeBridgeListing.preview image book offer).isSome
#guard (enroll deny book offer).isNone
#guard (enroll grant book {offer with fee := 51}).isNone
#guard (enroll grant book {offer with enabled := false}).isNone
#guard (enroll grant book {offer with home := -1}).isNone
#guard (enroll grant book {offer with decimals := -1}).isNone
#guard (enroll grant book {offer with decimals := 29}).isNone
#guard (enroll grant paid offer).isNone && (paid.entries 7).isNone
#guard (paid.entries 8).map (fun x => (x.asset,x.registrant,x.home,x.decimals,x.fee)) ==
  some (20,0,81,28,7)
#guard paid.ledger.balance 10 0 == 43 && paid.ledger.balance 10 1 == 7
#guard paid.ledger.balance 20 0 == 18 && paid.ledger.supply 10 == 50
#guard (free.entries 8).map (·.fee) == some 0 && free.ledger.balance 10 0 == 50
#guard (exempt.entries 8).map (fun x => (x.registrant,x.fee)) == some (1,7)
#guard exempt.ledger.balance 10 1 == 0 && exempt.ledger.balance 10 0 == 50
example {x} (ok : CodeBridgeImage.Checked x) :
    CodeBridgeListing.execute x.file deny book offer = none ∧
    (CodeBridgeListing.execute x.file deny book offer).getD book = book :=
  CodeBridgeListing.rollback ok (by decide +kernel) rfl
""", ROOT / "formal")

    def test_escrow_nonce_release_and_retirement(self):
        check_bundle(_image() + """
def first := commit image compact catalog controls grant start (send 4 12 9)
def second := commit image explicit catalog controls grant first (send 4 13 3)
def release := recv 5 12 4 2
def retired := recv 5 14 3 1
def refused := commit image compact catalog controls deny second release
def sent := commit image compact catalog controls grant refused release
def last := commit image explicit catalog controls deny sent retired
#guard (run image compact catalog controls grant start (send 4 12 9)).map Prod.snd == some (some 1)
#guard (run image explicit catalog controls grant first (send 4 13 3)).map Prod.snd == some (some 2)
#guard (second.outbound 12).map (fun x => (x.route,x.sender,x.recipient,x.amount,x.nonce)) ==
  some (4,0,112,9,1)
#guard (second.outbound 13).map (·.nonce) == some 2
#guard second.nextNonce 4 == 3 && second.nextNonce 5 == 1
#guard second.locked 7 == 12 && second.ledger.balance 10 0 == 38 && second.ledger.balance 10 1 == 12
#guard (execute image compact catalog controls grant second (send 5 12 1)).isNone
#guard (execute image explicit catalog controls grant second (recv 5 12 13 2)).isNone
#guard (preview image compact catalog controls second release).isSome
#guard (run image compact catalog controls deny second release).isNone
#guard refused.locked 7 == 12 && !refused.consumed 12 && refused.ledger.balance 10 2 == 0
#guard sent.consumed 12 && sent.locked 7 == 8 && sent.ledger.balance 10 2 == 4
#guard (run image explicit catalog controls deny sent retired).map Prod.snd == some none
#guard last.consumed 14 && last.locked 7 == 5 && last.ledger.balance 10 1 == 8
#guard last.ledger.supply 10 == 50 && last.ledger.balance 10 2 == 4
#guard (execute image compact catalog controls grant last (recv 4 14 2 2)).isNone
example {x} (ok : CodeBridgeImage.Checked x) :
    run x.file compact catalog controls deny start (send 4 12 9) = none ∧
    commit x.file compact catalog controls deny start (send 4 12 9) = start :=
  CodeBridgeCommit.rollback ok (.inr rfl)
""", ROOT / "formal")

    def test_remote_burn_mint_and_admission_rollback(self):
        check_bundle(_image() + """
def burn := send 6 20 5
def mint := recv 6 21 8 2
def refused := commit image explicit catalog controls deny start burn
def burned := commit image compact catalog controls grant refused burn
def failed := commit image compact catalog controls deny burned mint
def credited := commit image explicit catalog controls grant failed mint
#guard (preview image explicit catalog controls start burn).isSome
#guard (run image explicit catalog controls deny start burn).isNone
#guard refused.nextNonce 6 == 1 && (refused.outbound 20).isNone && refused.ledger.supply 20 == 18
#guard (execute image compact catalog controls grant start (send 6 20 19)).isNone
#guard burned.ledger.supply 20 == 13 && burned.ledger.balance 20 0 == 13
#guard burned.ledger.balance 20 1 == 0 && burned.nextNonce 6 == 2 && burned.locked 8 == 0
#guard (preview image compact catalog controls burned mint).isSome
#guard (execute image compact catalog controls deny burned mint).isNone
#guard !failed.consumed 21 && failed.ledger.balance 20 2 == 0 && failed.ledger.supply 20 == 13
#guard (execute image compact catalog controls grant failed ⟨6,21,8,.receive 1 2⟩).isNone
#guard (run image explicit catalog controls grant failed mint).map Prod.snd == some none
#guard credited.ledger.supply 20 == 21 && credited.ledger.balance 20 2 == 8
#guard credited.ledger.balance 20 3 == 0 && credited.consumed 21 && credited.locked 8 == 0
#guard (execute image compact catalog controls grant credited (recv 6 21 1 0)).isNone
def closed := initial {till with policy := fun _ => .closed}
#guard (preview image compact catalog controls closed mint).isSome
#guard (execute image compact catalog controls grant closed mint).isNone
#guard !(commit image compact catalog controls grant closed mint).consumed 21
""", ROOT / "formal")

    def test_batch_proof_rotation_and_cross_route_replay(self):
        check_bundle(_image() + """
open CodeBridgeHistory (Attempt)
def off : Controls 4 := {controls with paused := fun _ => true}
def rotated : Controls 4 := {controls with proofAuthority := 2}
def xs : List (Encoding × Attempt 4) :=
  [(compact,⟨off,grant,send 4 30 1⟩),
   (explicit,⟨controls,deny,send 4 30 1⟩),
   (compact,⟨controls,grant,send 4 30 10⟩),
   (explicit,⟨controls,grant,send 6 30 1⟩),
   (explicit,⟨controls,grant,send 6 31 7⟩),
   (compact,⟨controls,grant,recv 5 30 11 2⟩),
   (compact,⟨controls,grant,recv 5 30 4 2⟩),
   (explicit,⟨controls,deny,recv 4 32 2 1⟩),
   (explicit,⟨rotated,grant,recv 6 33 9 1⟩),
   (compact,⟨rotated,grant,⟨6,30,9,.receive 2 1⟩⟩),
   (compact,⟨rotated,grant,⟨6,33,9,.receive 2 1⟩⟩),
   (compact,⟨rotated,grant,send 4 34 3⟩)]
def history := CodeBridgeBatch.run image catalog start xs
def last := history.1
#guard (history.2.map (fun e => (e.outgoing,e.id))) ==
  [(true,30),(true,31),(false,30),(false,32),(false,33),(true,34)]
#guard last.locked 7 == 7 && last.ledger.balance 10 1 == 9 && last.ledger.balance 10 2 == 4
#guard last.ledger.supply 20 == 20 && last.ledger.balance 20 0 == 11 && last.ledger.balance 20 1 == 9
#guard last.nextNonce 4 == 3 && last.nextNonce 5 == 1 && last.nextNonce 6 == 2
#guard (last.outbound 30).map (fun r => (r.amount,r.route,r.nonce)) == some (10,4,1)
#guard (last.outbound 34).map (·.nonce) == some 2
#guard last.consumed 30 && last.consumed 32 && last.consumed 33 && !last.consumed 34
example {x} (ok : CodeBridgeImage.Checked x) :
    CodeBridgeBatch.run x.file catalog start xs =
      CodeBridgeHistory.run catalog start (xs.map Prod.snd) := CodeBridgeBatch.history ok
""", ROOT / "formal")

    def test_mutated_vm_payment_words_are_rejected(self):
        check_bundle(_image() + """
open CodeBridgeMachine (interpret)
def mutate (pc delta : Nat) :=
  {image with raw := image.raw ^^^ (delta <<< (8*image.offset + 32*pc))}
-- Exchange the two direct payment opcodes. The VM can emit each packet
-- but decoding rejects the mismatch between its PC and operation.
def badMint := mutate 2013 1
def badBurn := mutate 2694 1
def badMove := mutate 3263 14
#guard (interpret badMint (.finalize false (.minted false))).map
  (fun r => CodeBridgeDecode.packets r.log) == some [(2013,35,[.recipient,.field 57,.qty])]
#guard (interpret badBurn (.lock false (.burned false))).map
  (fun r => CodeBridgeDecode.packets r.log) == some [(2694,34,[.authority,.field 57,.qty])]
#guard (preview badMint compact catalog controls start (recv 6 51 2 2)).isNone
#guard (preview badBurn compact catalog controls start (send 6 52 3)).isNone
#guard (preview badMove compact catalog controls start (send 4 53 4)).isNone
#guard (CodeBridgeListing.preview badMove book offer).isNone
-- This isolated mutation leaves the fee-exempt path executable.
#guard (CodeBridgeListing.preview badMove book {offer with fee := 0}).isSome
""", ROOT / "formal")

    def test_malformed_writes_return_cell_and_scope(self):
        check_bundle(_image() + """
open CodeBridgeMachine (Event Result)
open CodeBridgeSpec (spec key ticket route)
def outbound := spec (.lock false (.moved false false false))
def inbound := spec (.finalize false (.released false false))
def listing := spec (.register .paid)
def lock := CodeBridgeStore.relay catalog start (send 4 5 7)
def release := CodeBridgeStore.relay catalog {start with locked := fun _ => 7} (recv 4 5 7 2)
def register := CodeBridgeStore.register book offer
def replace (r : Result) (a b : Event) :=
  {r with log := r.log.map fun v => if v == a then b else v}
example : (lock outbound).isSome = true ∧ (release inbound).isSome = true ∧
    (register listing).isSome = true := by decide +kernel
example : lock {outbound with final := .returned (.field 48)} = none := rfl
example : lock {outbound with log := outbound.log.dropLast} = none := rfl
example : lock (replace outbound (.write (ticket 50) (.encoded 3 .remote))
    (.write (ticket 50) (.encoded 3 .route))) = none := rfl
example : lock (replace outbound (.write (route 48) (.encoded 14 (.calc 0x10105 (.lit 16) (.lit 16))))
    (.write (route 48) (.encoded 14 (.calc 0x10105 (.field 48) (.lit 16))))) = none := rfl
example : release {inbound with log := inbound.log.dropLast} = none := rfl
example : release (replace inbound (.payment 3263 44 [.field 59,.recipient,.field 57,.qty,.raw 0])
    (.payment 3263 44 [.field 59,.recipient,.field 57,.qty,.raw 1])) = none := rfl
example : release (replace inbound (.write (key 34 (.field 4)) (.encoded 35 (.calc 0x10144 (.field 34) .qty)))
    (.write (key 34 (.field 4)) (.encoded 35 (.calc 0x10143 (.field 34) .qty)))) = none := rfl
example : register {listing with log := listing.log.dropLast} = none := rfl
example : register {listing with log := listing.log ++
    [.payment 3263 44 [.authority,.field 37,.field 45,.field 46,.raw 0]]} = none := rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

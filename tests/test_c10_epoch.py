# SPDX-License-Identifier: Apache-2.0
"""Exercise C10 auction transfers and signed journal binding."""
import os
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_c10 as proof
from check_asset_access import check_bundle

IMPORTS = """
import SoraSwap.CodeEpochBoundary
import SoraSwap.CodeEpochWindows
open SoraSwap CodeEpochBlocks CodeEpochMachine CodeEpochMove CodeEpochAccounting
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
"""

CLOSE = "import SoraSwap.CodeEpochClose\n" + IMPORTS + """
open CodeEpochExec CodeEpochNumeric
def _root_.SoraSwap.CodeEpochExec.Memory.without (m : Memory) (p : Place) : Memory :=
  {m with read := fun q => if q = p then none else m.read q}
def q (n : Nat) : Value := .qty (n * 10^28)
def shop : Memory where
  coin i := if i = 1 ∨ i = 2 then some (some 0) else none
  armed := true
  read
  | .scalar 0 => some (.integer 1) | .scalar 19 => some (.integer 100)
  | .scalar 25 => some (.integer 2) | .scalar 33 => some (.asset 1) | .scalar 29 => some (.asset 2)
  | .scalar 43 => some (.integer 900000) | .scalar 44 => some (.integer 1100000)
  | .scalar 54 => some (.integer 100000) | .scalar 45 => some (.integer 9) | .scalar 46 => some (.integer 3)
  | .scalar 48 | .scalar 49 => some (.integer 0)
  | .scalar 50 | .scalar 51 | .scalar 52 | .scalar 53 => some (.qty 0)
  | .row 47 3 => some (.integer 7) | .row 73 7 => some (.name 41) | .row 73 8 => some (.name 42)
  | .order 18 41 | .order 18 42 => some (.integer 1)
  | .order 9 41 | .order 9 42 => some (.integer 3)
  | .order 20 41 => some (.integer 1) | .order 20 42 => some (.integer 2)
  | .order 60 41 | .order 60 42 => some (.integer 1000000)
  | .order 64 41 => some (q 50) | .order 64 42 => some (q 30)
  | _ => none
/-- Both prices trade the whole ask, at different imbalances. -/
def lower (p : Place) := if p = .order 60 42 then some (Value.integer 900000) else shop.read p
def deep : Memory := {shop with read := lower}
def view (m : Memory) := (m.armed,
  [0,43,48,49,50,51,52,53,36,37,38,39,40].map (fun i => m.read (.scalar i)),
  [63,68,69,70,71].map (fun i => m.read (.row i 3)))
def run (body : Program) (m : Memory) : List (Nat × Bool) →
    Option (Nat ⊕ (Bool × List (Option Value) × List (Option Value)))
  | [] => some (.inr (view m))
  | (now,native)::rest =>
    match exec body now 5 (.root (if native then .trigger else .close)) [] m with
    | some (.ok (_,m)) => run body m rest
    | some (.error code) => some (.inl code)
    | none => none
def at_ (tick first last matched gap bids asks : Nat) : List (Option Value) :=
  [tick,first,last].map (some ∘ .integer) ++ [matched,gap,bids,asks].map (some ∘ q)
def place (tick : Nat) := at_ tick 1000000 1000000 30 20 50 30
def unclosed (p : List (Option Value)) := some (Value.integer 1) :: p ++ [none,none,none,none,none]
def opened := unclosed (at_ 900000 0 0 0 0 0 0)
def searched (tick : Nat) := unclosed (place tick)
def closed (height : Nat) := some (Value.integer 2) :: place 1200000 ++
  [some (.integer 1000000),some (q 30),some (q 50),some (q 30),some (.integer height)]
def archive : List (Option Value) :=
  [some (.integer 2),some (.integer 1000000),some (q 30),some (q 50),some (q 30)]
"""


class AuctionC10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Trace", "SoraSwap.CodeEpochBoundary",
                           "SoraSwap.CodeEpochWindows", "SoraSwap.CodeEpochRows",
                           "SoraSwap.CodeEpochScanIsolation", "SoraSwap.CodeEpochClose")

    def test_host_and_packets(self):
        check_bundle(IMPORTS + """
example : invoke known .move (fun _ => none) = none := by decide +kernel
example : invoke known .move (fun e => if e = positive then some false else none) =
    some ⟨.returned [.raw 0],[positive]⟩ := by decide +kernel
example : invoke known .move (fun e => if e = positive then some true else none) =
    none := by decide +kernel
example : (invoke known .move (replies true true)).map Result.final =
    some (.aborted 3 36) := by decide +kernel
example : (invoke known .move (replies true true)).map payments =
    some [] := by decide +kernel
example : (invoke known .move (replies true false)).map payments =
    some [.payment 2895 44 [.src,.dst,.asset,.qty,.raw 0]] := by decide +kernel
example : (invoke known .move (replies true false)).map exposed =
    some [.src,.dst,.src,.dst,.asset,.qty,.raw 0] := by decide +kernel
""", ROOT / "formal")

    def test_changed_words(self):
        # A substitution at the payment PC changes the actual execution,
        # even with the original test replies and inputs.
        check_bundle(IMPORTS + """
def change (word : Nat) := {known with move := known.move.set (2895 - 2842) word}
example : (change 0x60000022).fetch 2895 = some 0x60000022 := by decide +kernel
example : invoke (change 0x60000022) .move (replies true false) = none := by decide +kernel
example : invoke (change 0x6001002c) .move (replies true false) = none := by decide +kernel
example : (invoke (change 0x20528000) .move (replies true false)).map payments =
    some [] := by decide +kernel
example : calls known = [576,661,4189,4213,4960,4984,5220] := by decide +kernel
""", ROOT / "formal")

    def test_changed_crossing_words(self):
        # The scan compares the word returned by crossing_side with the
        # side of the settled order and branches on the answer. Settlement
        # compares the word for its own order with zero. A bid's deposit
        # is converted to base before lots. Change one word in each.
        check_bundle("import SoraSwap.CodeEpochScan\n" + IMPORTS + """
open CodeEpochOrder CodeEpochCapacity CodeEpochSizing
def hit := CodeEpochScan.Case.crosses true true
def inverted := {known with settle := known.settle.set (4848 - 3818) 0x41800039}
example : known.fetch 4848 = some 0x40800039 := by decide +kernel
example : (CodeEpochScan.execute known (CodeEpochScan.host hit)).map (·.exit) =
    some (.again CodeEpochScan.increment CodeEpochScan.increase) := by decide +kernel
example : (CodeEpochScan.execute inverted (CodeEpochScan.host hit)).map (·.exit) =
    some (.again CodeEpochScan.increment CodeEpochScan.carried) := by decide +kernel
-- Without an answer about the returned word there is no pass at all.
example : CodeEpochScan.execute known (fun e =>
    if e = .test 4902 0x1010a (.out 4898) .side then none else CodeEpochScan.host hit e) =
      none := by decide +kernel
-- Compare the returned word with itself instead of the settled side.
def selfCompared := {known with settle := known.settle.set (4901 - 3818) 0x205d8000}
example : (CodeEpochScan.execute selfCompared (CodeEpochScan.host hit)).map
    (·.log.contains (.test 4902 0x1010a (.out 4898) (.out 4898))) = some true := by decide +kernel
example : CodeEpochScan.execute selfCompared (CodeEpochScan.host hit) ≠
    some (CodeEpochScan.spec hit) := by decide +kernel

-- The helper asks limit <= tick for a bid.
def reversed := {known with crosses := known.crosses.set (2070 - 1967) 0x6001010d}
example : (invoke reversed .crosses (crossHost true true true false false false)).map Result.log =
    some [readSide,readLimit,isBid true,.test 2070 0x1010d (stored 60) .tick,isAsk true] := by
  decide +kernel
example : invoke reversed .crosses (crossHost true true true true false false) ≠
    some (crossLog true true true true false false) := by decide +kernel

-- The helper returns the side of a bid for an ask that accepts the price.
def mislabelled := {known with crosses := known.crosses.set (2081 - 1967) 0x34d80002}
example : (invoke known .crosses (crossHost true true false false true true)).map Result.final =
    some (.returned [flag false true]) := by decide +kernel
example : (invoke mislabelled .crosses (crossHost true true false false true true)).map Result.final =
    some (.returned [flag true true]) := by decide +kernel

-- Settlement compares the word for its own order with one instead of zero.
def ownReversed := {known with settle := known.settle.set (4490 - 3818) 0x34580002}
example : (invoke ownReversed (.root .settle) (CodeEpochSettle.replies .live true .outside)).map
    (·.log.contains (.test 4491 0x1010a (.out 4487) (.lit 2))) = some true := by decide +kernel
example : invoke ownReversed (.root .settle) (CodeEpochSettle.replies .live true .outside) ≠
    some (CodeEpochSettle.full .live true .outside) := by decide +kernel

-- Pass the quote deposit itself to whole_lots.
def unconverted := {known with capacity := known.capacity.set (696 - 663) 0x313fc040}
example : (invoke unconverted .capacity (capacityHost true false false)).map (·.log.getLast?) =
    some (some (.call 702 .whole [.out 682,.lot])) := by decide +kernel

-- Round the converted deposit up.
def generous := {known with capacity := known.capacity.set (721 - 663) 0x20b80003}
example : (invoke generous .capacity (capacityHost true false false)).map (·.log.getLast?) =
    some (some (.call 702 .whole [.div 0x10147 (.out 682) (.out 719) .digits ceilMode,.lot])) := by
  decide +kernel
example : invoke generous .capacity (capacityHost true false false) ≠
    some (capacityLog true false false) := by decide +kernel
""", ROOT / "formal")

    def test_close_runs(self):
        # Two crossing orders at price 1 on the grid 0.9, 1 and 1.1. The
        # trigger evaluates two prices, anyone the third, and a third call
        # closes. Each call executes the actual words on the storage which
        # the previous one left. Lean evaluates these runs. The proofs for
        # all storage are in CodeEpochClose.
        check_bundle(CLOSE + """
#guard run known shop [(99,false)] = some (.inl 8)
#guard run known shop [(99,true)] = some (.inr (true,opened,[none,none,none,none,none]))
#guard run known shop [(100,true)] = some (.inr (true,searched 1100000,[none,none,none,none,none]))
#guard run known shop [(100,true),(101,false)] =
    some (.inr (true,searched 1200000,[none,none,none,none,none]))
#guard run known shop [(100,true),(101,false),(102,true)] = some (.inr (false,closed 102,archive))
-- Anyone can make the last call. The trigger then finds a closed epoch
-- and disables itself. Another close is refused.
#guard run known shop [(100,true),(101,false),(102,false)] = some (.inr (true,closed 102,archive))
#guard run known shop [(100,true),(101,false),(102,false),(103,true)] =
    some (.inr (false,closed 102,archive))
#guard run known shop [(100,true),(101,false),(102,false),(103,false)] = some (.inl 7)
-- Missing asset definitions, first row number and row name.
#guard run known {shop with coin := fun _ => none} [(100,false)] = some (.inl 35)
#guard run known (shop.without (.row 47 3)) [(100,false)] = some (.inl 28)
#guard run known (shop.without (.row 73 8)) [(100,true)] = some (.inl 28)
""", ROOT / "formal")

    def test_changed_close_words(self):
        # Change one word of the close and run the same calls. Each
        # case first shows the word of the image.
        check_bundle(CLOSE + """
def all := [(100,true),(101,false),(102,false)]
#guard run known shop all = some (.inr (true,closed 102,archive))

-- Compare the height with the deadline inclusively.
def late := {known with closeImpl := known.closeImpl.set (885 - 851) 0x6001010d}
example : known.fetch 885 = some 0x6001010c := by decide +kernel
#guard run late shop [(100,false)] = some (.inl 8)

-- Prefer the larger imbalance at equal volume.
def farther := {known with closeImpl := known.closeImpl.set (1227 - 851) 0x6001014e}
example : known.fetch 1227 = some 0x6001014c := by decide +kernel
#guard run known deep [(100,false),(100,false)] =
    some (.inr (true,searched 1200000,[none,none,none,none,none]))
#guard run farther deep [(100,false),(100,false)] =
    some (.inr (true,unclosed (at_ 1200000 900000 900000 30 24 54 30),[none,none,none,none,none]))

-- Allow 64 prices in one call instead of two.
def eager := {known with closeImpl := known.closeImpl.set (1090 - 851) 0x34580037}
example : known.fetch 1090 = some 0x34580015 := by decide +kernel
#guard run eager shop [(100,false)] =
    some (.inr (true,searched 1200000,[none,none,none,none,none]))

-- Count the orders which are not active.
def revived := {known with totals := known.totals.set (5781 - 5624) 0x6001010b}
example : known.fetch 5781 = some 0x6001010a := by decide +kernel
#guard run revived shop [(100,false)] =
    some (.inr (true,unclosed (at_ 1100000 0 1000000 0 0 0 0),[none,none,none,none,none]))

-- Read one row past the last.
def onward := {known with totals := known.totals.set (5714 - 5624) 0x6001010e}
example : known.fetch 5714 = some 0x6001010f := by decide +kernel
#guard run onward shop [(100,false)] = some (.inl 28)

-- Leave the trigger enabled after the close.
def armed := {known with trigger := known.trigger.set (2969 - 2910) 0x34580006}
example : known.fetch 2969 = some 0x34580002 := by decide +kernel
#guard (run armed shop [(100,true),(101,true),(102,true)]).map (·.map id Prod.fst) =
    some (.inr true)
""", ROOT / "formal")

    def test_close_assumptions(self):
        # The relation between storage and the source model holds for the
        # storage above, and for every accepted order history.
        check_bundle(CLOSE + """
open CodeEpochClose in
example {N : Nat} (t : AuctionScan.Table) (c : AuctionBook.Projection.Config)
    (b : AuctionBook.Projection.Book N) : ∃ m, Stands m t c b (AuctionResume.Projection.start c.grid) :=
  ⟨_,stands t c b⟩
""", ROOT / "formal")

    def test_caller_uses_actual_operands(self):
        check_bundle(IMPORTS + """
open CodeEpochPrepare
-- Word 5215 previously stored r9 (the request quantity). Store r7 instead.
def wrongAmount := {known with submit := known.submit.set (5215 - 5003) 0x313fc098}
example : observe wrongAmount .submit initialized = some (5221,
    [.lookup (.lit 28),.call 5220 .move [.authority,.field (.lit 28),.asset,.asset]]) := by
  decide +kernel
-- Word 562 now requests the base asset in the bid refund.
def wrongCoin := {known with cancel := known.cancel.set (562 - 262) 0x34500021}
example : observe wrongCoin .cancelBid initialized = some (577,
    [.lookup (.lit 28),.lookup (.lit 33),
     .call 576 .move [.field (.lit 28),.authority,.field (.lit 33),.qty]]) := by
  decide +kernel
example : observe known .cancelBid (fun _ => none) = none := by decide +kernel
example : observe known .submit (fun _ => some false) = none := by decide +kernel
example : CodeEpochBind.quantity known CodeEpochOrder.present 100 (.root .cancel) .qty = none := by
  decide +kernel
example : CodeEpochBind.quantity known (fun _ => some false) 100 (.root .cancel) (.out 416) = none := by
  decide +kernel
""", ROOT / "formal")

    def test_entry_guards(self):
        check_bundle(IMPORTS + """
example : (initial (.root .initEpoch)).reg 11 = .raw 4 := by decide +kernel
example : (initial (.root .configure)).reg 11 = .raw 7 := by decide +kernel
example : (initial .running).reg 10 = .raw 0 := by decide +kernel
example : (invoke known (.root .cancel) (fun _ => some false)).map CodeEpochBind.movements =
    some [] := by decide +kernel
example : (invoke known (.root .settle) (fun e => some (e != CodeEpochSettle.holder))).map
    Result.final = some (.aborted 3 25) := by decide +kernel
example : (invoke known (.root .settle) (fun e => some (e != CodeEpochSettle.pending))).map
    CodeEpochBind.movements = some [] := by decide +kernel
example : (invoke known (.root .submit) (CodeEpochSubmit.replies false false false)).map
    CodeEpochBind.movements = some [] := by decide +kernel
""", ROOT / "formal")

    def test_signed_row(self):
        check_bundle(IMPORTS + """
open AuctionPosted MultiSigner
example {n : Nat} {p : SignerTimeline.Population} {d : PostedHistory.Policy n}
    {file : CodeC10Policy.Loaded} {c : Manager n} {s v : AuctionPosted.State n}
    {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}
    (ok : CodeEpochImage.Checked file) (coherent : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users s.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode) (initial : Ready c s)
    (scan : PostedHistory.scan (AuctionPosted.step d c) s
      (PostedHistory.posted s.ledger xs) = some v)
    (split : journal s.ledger xs = before ++ row :: after) :
    ∃ k req auth first last actor r,
      row.tag = some (k,req) ∧ SharedSafety.Protected xs k ∧
      CodeEpochPosting.Matched file.file auth first last c actor r row.op := by
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s0,s1,r,actor,id,i,j,delivery,receipt,secure,
    app,paid,early,sent,pos,name,live,matched,protectedFiles⟩ :=
    CodeEpochPosting.atRow ok coherent accepted codec initial scan split
  exact ⟨_,_,_,_,_,_,_,receipt.identified,secure.privateKey,matched⟩
""", ROOT / "formal")

    def test_missing_image(self):
        with self.assertRaisesRegex(ValueError, "missing epoch"):
            proof.verify(proof.Images({}, {}), None, {}, [], ROOT)

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "no selected C10 artifacts")
    def test_compiled_epoch(self):
        snap = proof.Snapshot.read(ROOT)
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "batch_amm/epoch_auction.to").read_bytes()
        name = proof.EPOCH
        images = proof.Images({name: {"artifact_hex": raw.hex()}}, {name: []})
        nodes = {k: v for k, v in proof.access.graph(snap).items() if k.startswith(name + ".")}
        roots = {op: [k for k in names if k in nodes] for op, names in snap.origins().items()}
        public = [f"{name}.{m}" for m in
                  proof.public_functions(snap.sources[ROOT / "contracts/batch_amm/epoch_auction.ko"])]
        source, _ = proof.projection(images, SimpleNamespace(origins=lambda: roots), nodes, public)
        for theorem in ("epochImage", "epochWindows", "epochPacket", "epochSubmit", "epochCancel",
                        "epochRefund", "epochFirstFill", "epochSizing", "epochReceipt", "epochScanIsolation",
                        "epochFields", "epochIsolation", "epochRefundRow", "epochClose", "epochEnds"):
            self.assertIn("`" + theorem, source)
        self.assertIn("CodeEpochRows.Batch", source)
        check_bundle(source, ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

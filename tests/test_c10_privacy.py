# SPDX-License-Identifier: Apache-2.0
"""Synthetic C10 observer and coverage tests. No signing material is needed."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


PRELUDE = r"""
import Lean
import SoraSwap.CodeC10Locations
open SoraSwap SoraSwap.CodeC10Privacy
open SoraSwap.ClientEcho (utf8)
open SoraSwap.SignerTimeline (Population)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def names : CodePublicFrame.Names 2 :=
  ⟨fun i => if i = 10 then "Q" else "G",fun i => if i = 0 then "Ada" else "Bo"⟩
def opening : Ledger.State 2 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def inputs (ts : List String) : ClientEcho.Credentials := ⟨none,none,ts⟩
def channels := [Channel.publication,.frame,.combined]
def checks (ps : List Packet) (token : String) :=
  channels.map fun ch => ClientEcho.Projection.passed codec (inputs [token]) (chunks ch ps)
"""


BOUNDARIES = r"""
-- Choose short, distinct fields so the three concatenations can be
-- checked by hand. The registration frame alone carries the middle fields.
def registrations : List (Ledger.Op 2) := [⟨10,.registerOnce⟩,⟨11,.registerOnce⟩]
def extras := [["a","b","c","Z"],["e","f","g","Y"]]
def packets := projected names registrations extras
def history (p : Population) (entry : AssetAccess.Entry) : List (MultiSigner.Step p 2) :=
  [.invoke ⟨⟨entry,fun _ _ => true,registrations⟩,none⟩]
"""


class C10PrivacyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Locations")

    def test_addressed_writes(self):
        proofs = r"""
def router := CodeC10Catalog.book.filter fun c => c.name == "dlmm.dlmm_router.route_swap_impl"

theorem visibleSites :
    router.map (fun c => c.op) = List.replicate 4 AssetAccess.Op.transfer ∧
    router.map (fun c => (c.ordinal,c.pc)) = [(0,1520),(1,1574),(2,1623),(3,1677)] := by
  decide +kernel

theorem origins {files bundle table} (h : CodeC10Coverage.Verified files bundle table) :
    CodeC10Locations.Disclosure files bundle :=
  CodeC10Locations.disclosure h

theorem noSourceRows {n : Nat} {p : Population} (s : Ledger.State n)
    (d : PostedHistory.Policy n) (m : WriterAmounts.Model n) (i : Nat) (key : String × Nat) :
    ¬ CodeC10Locations.Origin (p := p) s [] d m i key := by
  rintro ⟨before,row,after,split,_⟩
  simp [MultiSigner.journal] at split
"""
        check_bundle(PRELUDE + proofs + theorem_audit(
            ("visibleSites", "origins", "noSourceRows")), ROOT / "formal")

    def test_all_write_kinds_and_reconstruction(self):
        proofs = r"""
def reader : CodePublicFrame.Reader 2 :=
  ⟨fun s => if s = "Q" then some 10 else none,
   fun s => if s = "Ada" then some 0 else if s = "Bo" then some 1 else none⟩
def ops : List (Ledger.Op 2) :=
  [⟨10,.registerOnce⟩,⟨10,.mint 0 (2*10^28)⟩,⟨10,.transfer 0 1 (125*10^26)⟩,
   ⟨10,.burn 1 (25*10^26)⟩]
def metadata := [["SALE","29","1","demo"],[],["scope"],[]]
def services : List CodePublicFrame.Packet :=
  [(.register,some ["Q","SALE","29","1","demo"]),(.mint,some ["Ada","Q","2"]),
   (.transfer,some ["Ada","Bo","Q","1.25","scope"]),(.burn,some ["Bo","Q","0.25"])]
def published :=
  [["Q","demo"],["Ada","Q","2"],["Ada","Bo","Q","1.25","scope"],["Bo","Q","0.25"]]
def literals : CodeC10Exposure.Literals := ⟨"scope","SALE","29","1"⟩
def tags := ops.map (fun o => AssetTrace.kind o.action)
theorem disclosures :
    services.filterMap CodeC10Exposure.domain = ["demo"] ∧
    CodeC10Exposure.rebuild literals tags ["demo"] = metadata ∧
    CodeC10Exposure.rebuild literals tags ["different"] ≠ metadata ∧
    CodeC10Exposure.rebuild literals (tags ++ [.register]) ["demo","next"] =
      metadata ++ [["SALE","29","1","next"]] ∧
    (services ++ services).filterMap CodeC10Exposure.domain = ["demo","demo"] ∧
    CodeC10Exposure.rebuild literals tags.tail [] = metadata.tail := by
  decide +kernel

theorem observations :
    services.map CodePublicFrame.extra = metadata ∧
    projected names ops metadata = services.map CodeC10Events.expand ∧
    (projected names ops metadata).map (fields .publication) = published ∧
    (projected names ops metadata).map (fields .frame) = services.map (fun p => p.2.getD []) ∧
    projected names ops metadata ≠ projected names ops [["SALE","29","1","demo"],[],["other"],[]] ∧
    projected names ops metadata ≠ projected names ops [["SALE","28","1","demo"],[],["scope"],[]] := by
  decide +kernel

-- Equality of structured observations retains field boundaries, even
-- when all three separator-free scan streams are identical.
def aliases : CodePublicFrame.Names 2 :=
  ⟨fun i => if i = 10 then "BC" else "C",fun i => if i = 0 then "A" else "AB"⟩
theorem fieldBoundaries :
    let lhs := projected aliases [⟨10,.mint 0 (10^28)⟩] [[]]
    let rhs := projected aliases [⟨11,.mint 1 (10^28)⟩] [[]]
    lhs ≠ rhs ∧ channels.map (stream · lhs) = channels.map (stream · rhs) := by
  decide +kernel

theorem rebuilt :
    CodePublicLog.decode reader services = some ops ∧
    (CodePublicLog.reconstruct reader opening services).map
      (fun z => (z.balance 10 0,z.balance 10 1,z.supply 10)) =
        some (75*10^26,10^28,175*10^26) ∧
    CodePublicLog.decode reader [(.transfer,some ["Ada","Bo","Q","1.25"])] = none ∧
    CodePublicLog.decode reader [(.burn,none)] = none := by
  decide +kernel
"""
        check_bundle(PRELUDE + proofs + theorem_audit(
            ("disclosures", "observations", "fieldBoundaries", "rebuilt")), ROOT / "formal")

    def test_distinct_field_and_event_boundaries(self):
        proofs = r"""
theorem boundaries :
    channels.map (fun ch => stream ch packets) =
      [utf8 "QZGY",utf8 "QabcZGefgY",utf8 "QZQabcZGYGefgY"] ∧
    checks packets "QZG" = [false,true,true] ∧
    checks packets "ZGe" = [true,false,true] ∧
    checks packets "ZQ" = [true,true,false] ∧
    checks packets "bc" = [true,false,false] ∧
    checks packets "quiet" = [true,true,true] := by
  decide +kernel

-- A split Unicode escape is visible only after concatenation and decoding.
def escaped := [CodeC10Events.expand (.register,some ["Q","a","b","c","a\\u00"]),
  CodeC10Events.expand (.mint,some ["41","Q","1"])]
theorem decoded :
    ClientEcho.Projection.clean codec (inputs ["aA"]) (utf8 "a\\u0041") = true ∧
    checks escaped "aA" = [false,false,false] ∧
    checks [(.register,some (["a\\u00","41"],["a\\u00","x","y","z","41"]))] "aA" =
      [false,true,false] ∧
    checks [(.mint,some (["a","Q","1"],["a","Q","1"])),
      (.burn,some (["β","Q","2"],["β","Q","2"]))] "1β" = [false,false,false] := by
  decide +kernel

-- No observed signer events occur in this fixture. The population
-- remains arbitrary. The actual Checked predicate must require all views.
theorem allViews (p : Population) (entry : AssetAccess.Entry) (t : String) (nonempty : t ≠ "") :
    Checked codec (inputs [t]) [] [t] names opening (history p entry) extras =
      (checks packets t).all id := by
  have ready : PrivateCoverage.ready codec (inputs [t]) (MultiSigner.events (history p entry))
      [] [t] = true := by
    simp [PrivateCoverage.ready,MultiSigner.events,history,inputs,ClientEcho.Projection.selected,
      ClientEcho.Projection.original,ResponseTokens.basicSeeds,nonempty]
  have writes : (MultiSigner.journal opening (history p entry)).map MultiSigner.Row.op =
      registrations := by rfl
  simp only [Checked,PrivateCoverage.scan,ready,writes,Bool.true_and,checks,
    channels,packets,List.all_map,Function.comp_def,id]
"""
        check_bundle(PRELUDE + BOUNDARIES + proofs + theorem_audit(
            ("boundaries", "decoded", "allViews")), ROOT / "formal")

    def test_missing_credential_and_capture_coverage(self):
        proofs = r"""
theorem absent (p : Population) (entry : AssetAccess.Entry)
    (event : BrowserSubmission.Event (p.context 3)) :
    Checked codec (inputs []) [] ["quiet"] names opening (history p entry) extras = false ∧
    Checked codec (inputs [""]) [] [""] names opening (history p entry) extras = false ∧
    Checked codec (inputs []) [3] [] names opening (history p entry) extras = false ∧
    PrivateCoverage.scan codec (inputs []) [SignerTimeline.Event.send (p := p) 3 event] [] [] [] =
      false ∧
    PrivateCoverage.scan codec (inputs []) [SignerTimeline.Event.exposeKey (p := p) 3] [] [] [] =
      false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A projection by itself uses zipWith. The signed capture theorem
-- separately requires one event for every committed journal position.
theorem missingEvent (p : Population) (entry : AssetAccess.Entry)
    (d : PostedHistory.Policy 2) (m : WriterAmounts.Model 2)
    (ticks : AssetIntent.Ticket → Option (SourceBatch.Tick 2))
    (e : CodeC10Events.Event Nat String) :
    ¬ CodeC10Capture.Capture d m ticks opening (history p entry) [e] := by
  intro h
  have mismatch : 1 = 2 := h.count
  contradiction
"""
        check_bundle(PRELUDE + BOUNDARIES + proofs + theorem_audit(
            ("absent", "missingEvent")), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

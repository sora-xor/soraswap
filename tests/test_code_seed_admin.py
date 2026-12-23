# SPDX-License-Identifier: Apache-2.0
"""Initializer, linked owner calls and the exact permission pair."""
import unittest

from lean_test_support import build_lean_modules
from test_code_seed_image import ROOT, _seed, _table, _words
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeSeedAdmin
open SoraSwap CodeSeedAdmin
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
def cfg : Config 6 := ⟨0,1,2,3,[0,42,255],10,20⟩
def row : Store 6 := ⟨cfg,true,true,⟨5,11,13,17⟩,37⟩
def host (actor : Fin 6) : Host 6 Nat :=
  ⟨actor,true,fun p => match p with
    | 0 => none
    | 1 => some "CanTransfer"
    | _ => some "CanTransferAsset",
   fun data => if data = cfg.pool then some 4 else some 5⟩
def book : Book 6 Nat := ⟨row,fun i p => i == 5 || p == 7⟩
def call (actor : Fin 6) (q : Request Nat) : Call 6 Nat := ⟨host actor,q,true⟩
""" + f"def image : CodeImage.File := {_seed(_table(), _words())}\n"


class SeedAdminTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedAdmin")

    def test_all_separation_checks_and_freshness(self):
        check_bundle(MODEL + """
def invalid : List (Config 6 × Nat) :=
  [({cfg with base := 20},1),({cfg with executor := 0},2),({cfg with factory := 0},2),
   ({cfg with factory := 2},2),({cfg with guardian := 0},2),({cfg with guardian := 2},2),
   ({cfg with guardian := 3},2)]
#guard invalid.all fun (c,k) => !decide (Separated c) &&
  ((CodeSeedGuards.inspect image (init c)).map (·.final) == some (.aborted 2 k)) &&
  (writes image c).isNone && (deploy image c none).isNone
#guard writes image cfg == some (storage (initial cfg))
#guard (deploy image cfg none).map storage == some (storage (initial cfg))
#guard (deploy image cfg (some row)).isNone
#guard (storage (initial cfg)).map Prod.fst == [16,0,9,12,4,6,8,10,11,18,21,22,23,24]
#guard ((storage (initial cfg)).lookup 4) == some (5,.bytes [0,42,255])
#guard ((storage (initial cfg)).lookup 12) == some (13,.integer 1)
#guard ((storage (initial cfg)).lookup 24) == some (13,.integer 0)
#guard (unpack (storage row)).map storage == some (storage row)
#guard (unpack (storage row).reverse).isNone
#guard (unpack ((storage row).set 3 (12,13,.integer 2))).isNone
""", ROOT / "formal")

    def test_guardian_cannot_resume_and_bad_integers_abort(self):
        check_bundle(MODEL + """
def p (i : Fin 6) (z : Int) := run image row (host i) (.pause z)
#guard p 0 0 == some (.set false) && p 0 1 == some (.set true)
#guard p 1 0 == some (.aborted 3) && p 1 1 == some (.set true)
#guard p 2 0 == some (.aborted 3) && p 3 1 == some (.aborted 4)
#guard [(-1 : Int),2,4611686018427387904].all fun z => p 0 z == some (.aborted 6)
#guard run image row {host 0 with admin := false} (.pause 0) == some .denied
def paused (i : Fin 6) (z : Int) := (commit image book (call i (.pause z))).store
#guard storage (paused 0 0) == storage {row with paused := false}
#guard storage (paused 1 0) == storage row
#guard storage (commit image book {call 0 (.pause 0) with accepted := false}).store == storage row
def gateFail := CodeSeedSpec.spec (.ownerCheck false)
#guard execute image row (host 1) (.pause 0) == some ⟨.aborted 2 3,
  [.test 918 0x1010a .paused (.lit 17),.test 931 0x1010a .paused (.lit 15),
    .call 1004 .ownerCheck []] ++ gateFail.log⟩
""", ROOT / "formal")

    def test_name_lookup_account_result_and_exact_payload(self):
        check_bundle(MODEL + """
def p (i : Fin 6) (k : Nat) (b : Bool) := run image row (host i) (.permission k b)
#guard p 0 2 true == some (.change cfg.pool 4 2 true)
#guard p 0 7 false == some (.change cfg.pool 4 7 false)
#guard p 0 0 false == some (.aborted 10) && p 0 1 true == some (.aborted 10)
#guard p 1 0 false == some (.aborted 3) && p 1 2 true == some (.aborted 3)
#guard run image row {host 0 with admin := false} (.permission 2 true) == some .denied
#guard run image row {host 0 with account := fun _ => none} (.permission 2 true) ==
  some (.unavailable cfg.pool)
#guard run image {row with config.pool := [42]} (host 0) (.permission 2 true) ==
  some (.change [42] 5 2 true)
#guard [0,1,2,7].all fun k => execute image row (host 1) (.permission k true) ==
  some ⟨.aborted 2 3,.call 826 .ownerCheck [] :: (CodeSeedSpec.spec (.ownerCheck false)).log⟩
#guard [0,1,2,7].all fun k =>
  let r := execute image row (host 0) (.permission k false)
  (r.map (fun t => (t.log.drop 5).take 3)) ==
    some [.publish .json,.publish (.lit 31),.readName .json (.lit 31)]
def grant := call 0 (.permission 2 true)
def deny := call 0 (.permission 7 false)
def changed := [grant,deny].foldl (commit image) book
#guard storage changed.store == storage row
#guard changed.granted 4 2 && !changed.granted 4 7 && !changed.granted 4 3
#guard changed.granted 5 7 && changed.granted 5 2 && !changed.granted 3 2
#guard !(commit image book {grant with accepted := false}).granted 4 2
#guard (commit image book {deny with accepted := false}).granted 4 7
""", ROOT / "formal")

    def test_arbitrary_sequences_preserve_accounting_and_untouched_rights(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (ok : CodeSeedImage.Checked x) (rs : List (Call 6 Nat))
    (guardian : ∀ r ∈ rs, r.host.actor = 1) :
    let a := rs.foldl (commit x.file) book
    storage a.store = storage row ∧ a.granted 4 2 = false := by
  obtain ⟨fixed,start,totals,last⟩ := immutable x.file book rs
  have value := locked ok book rs rfl (by
    intro r mem _ _ _
    rw [guardian r mem]
    decide)
  have absent := protectedRight ok book rs 4 2 (by
    intro r mem _ _ _ allowed
    have bad := allowed.2.1
    rw [guardian r mem] at bad
    exact (show (1 : Fin 6) ≠ book.store.config.owner by decide) bad)
  refine ⟨?_,absent⟩
  dsimp only [storage]
  rw [fixed,start,totals,last,value]
  rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()

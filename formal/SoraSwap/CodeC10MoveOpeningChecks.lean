/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveOpening
import SoraSwap.StatePrincipals

/-!
Synthetic payment openings under a verified C10 image bundle. The
fixtures use the public typed record examples and local instance labels.
They exercise both a point proof and reads shadowed by earlier updates.
-/
namespace SoraSwap.CodeC10MoveOpeningChecks
open CodeC10MoveOpening (verify check typed exact_check converted lookups)
open CodeC10Moves (Bundle)
open CodeC10Policy (Loaded)
open CodeMoveSpec (Call)
open CodeMoveStorage (Snapshot location host read)
open CodeMoveOpening (staged journal)
open StatePrincipals (codec settlement assetRaw accountRaw assetPath db assetProof accountProof)
open StateJournal (Event needed)
open StatePoint (commitment)
open StateRoot (Bytes)

variable {files : List Loaded}

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

/-- The deliberately wrong converter must not control a perps replay. -/
def blank : Snapshot :=
  ⟨codec,fun k => (CodeC10Special.site k).owner,fun _ => none,
    fun text => if text = settlement then some 7 else none,fun _ => some 3⟩

def cover : Call 2 := ⟨.cover,0,1,7,9,"",0⟩
def options : Call 2 := {cover with kind := .options}
def margin : Call 2 := {cover with kind := .margin,market := "spot"}
def perps : Call 2 := {cover with kind := .perps,whole := 3,quantity := 3 * 10^28}

def atRoot := staged blank db []
def erased : List Event := [.delete assetPath]
def restored : List Event := erased ++ [.set assetPath assetRaw]
def optionPath := (location blank .options "").getD []
def collateral := (location blank .collateral "spot").getD []
def vault := (location blank .vault "spot").getD []
def configured : List Event := [.set collateral assetRaw,.set vault accountRaw]
def market := staged blank none configured

def Records (files : List Loaded) :=
  verify files atRoot cover = true ∧
  verify files (staged blank none [.set optionPath assetRaw]) options = true ∧
  verify files blank {cover with asset := 0} = false ∧
  verify files (staged blank none [.set assetPath accountRaw]) cover = false ∧
  verify files (staged blank none [.set assetPath (assetRaw ++ [0])]) cover = false ∧
  verify files {atRoot with resolve := fun _ => none} cover = false ∧
  verify files atRoot {cover with asset := 8} = false ∧
  verify files atRoot {cover with quantity := 0} = false ∧
  verify files atRoot options = false

theorem records (ok : Bundle files) : Records files := by
  simp only [Records,Bool.eq_false_iff,ne_eq,exact_check ok,CodeMoveSnapshot.Supports,options,cover]
  decide +kernel

def CoverOpening (files : List Loaded) :=
  check files atRoot cover (commitment db) [] [assetProof] = true ∧
  check files atRoot cover (commitment db) [] [accountProof] = false ∧
  check files atRoot cover (commitment db) [] [] = false ∧
  check files atRoot cover (commitment db) [] [assetProof,assetProof] = false ∧
  check files atRoot cover (commitment db) erased [] = false ∧
  verify files (staged blank db erased) cover = false ∧
  check files atRoot cover (commitment db) restored [] = true ∧
  check files atRoot cover (commitment db) restored [assetProof] = false

theorem cover_opening (ok : Bundle files) : CoverOpening files := by
  have paid := (records ok).1
  simp only [CoverOpening,check,paid,Bool.true_and,Bool.eq_false_iff,ne_eq,exact_check ok]
  simp only [CodeMoveSnapshot.Supports,cover]
  decide +kernel

/-- The second collateral lookup sees the same key. The supplied writes
    cover all reads, so the opening needs no point proofs. -/
theorem observed_paths :
    collateral ≠ vault ∧
    journal market [] margin = [.get collateral (some assetRaw),.get vault (some accountRaw),
      .get collateral (some assetRaw),.payment] ∧
    needed (journal market [] margin) = [collateral,vault] ∧
    needed (journal market [.set vault accountRaw] margin) = [collateral] ∧
    needed (journal market configured margin) = [] := by
  decide +kernel

def MarginOpening (files : List Loaded) :=
  check files market margin (commitment none) configured [] = true ∧
  check files market margin (commitment none) [] [] = false ∧
  check files market margin (commitment none) (configured ++ [.delete vault]) [] = false ∧
  check files market margin (commitment none) (configured ++ [.delete collateral]) [] = false ∧
  verify files (staged blank none (configured ++ [.delete vault])) margin = false ∧
  verify files (staged blank none (configured ++ [.set collateral accountRaw])) margin = false ∧
  verify files market {margin with asset := 8} = false ∧
  verify files market {margin with market := "elsewhere"} = false

theorem margin_opening (ok : Bundle files) : MarginOpening files := by
  simp only [MarginOpening,check,Bool.eq_false_iff,ne_eq,Bool.and_eq_true,exact_check ok,
    CodeMoveSnapshot.Supports,margin]
  decide +kernel

def Trace (files : List Loaded) :=
  let env := host (typed (staged market none configured))
  (CodeC10MovePrivacy.observe files env margin).map lookups =
    some [(24,some "spot"),(21,some "spot"),(24,some "spot")] ∧
  CodeC10Moves.dispatch files env margin = some [⟨7,.transfer 0 1 9⟩]

theorem trace (ok : Bundle files) : Trace files := by
  have safe : ¬ StateJournal.ConflictAt none [] := by simp [StateJournal.ConflictAt]
  exact (CodeC10MoveOpening.traced ok (by decide) safe (margin_opening ok).1).2

/-- Changing the contents of a present vault and an unrelated record
    does not change the margin observation. The vault address itself
    is not decoded by this helper. -/
def hidden := staged blank none (configured ++ [.set vault [],.set assetPath accountRaw])

def Private (files : List Loaded) :=
  CodeC10MovePrivacy.observe files (host (typed market)) margin =
    CodeC10MovePrivacy.observe files (host (typed hidden)) margin ∧
  CodeC10Moves.dispatch files (host (typed market)) margin =
    CodeC10Moves.dispatch files (host (typed hidden)) margin

theorem private_records (ok : Bundle files) : Private files := by
  apply CodeC10MoveOpening.private_records ok
  simp only [CodeMoveFootprint.Same,margin]
  decide +kernel

def Quantities (files : List Loaded) :=
  verify files blank perps = true ∧
  verify files blank {perps with quantity := 3} = false ∧
  verify files blank {perps with quantity := perps.quantity + 1} = false ∧
  verify files blank {perps with whole := 0} = false ∧
  verify files blank {perps with whole := -3} = false ∧
  verify files blank {perps with destination := 0} = false ∧
  verify files blank {perps with whole := 2^511,quantity := 2^511 * 10^28} = false

theorem quantities (ok : Bundle files) : Quantities files := by
  simp only [Quantities,Bool.eq_false_iff,ne_eq,exact_check ok,CodeMoveSnapshot.Supports,perps,typed,
    CodeMoveConversion.exact]
  decide +kernel

open CodeMoveConversion (integer quantity)
open NumericFrame (envelope parse)

theorem conversion (ok : Bundle files) :
    blank.convert 3 = some 3 ∧
    CodeMoveConversion.output (envelope (integer 3)) = some (envelope (quantity 3)) ∧
    parse (envelope (quantity 3)) = some (quantity 3) ∧
    NumericScalar.value (quantity 3) = .quantity (3 * 10^28) :=
  ⟨rfl,(converted ok (quantities ok).1 rfl).2.2.2⟩

structure Examples (files : List Loaded) : Prop where
  records : Records files
  cover : CoverOpening files
  margin : MarginOpening files
  trace : Trace files
  privacy : Private files
  perps : Quantities files
  envelope : CodeMoveConversion.output (NumericFrame.envelope (integer 3)) =
    some (NumericFrame.envelope (quantity 3))

theorem examples (ok : Bundle files) : Examples files :=
  ⟨records ok,cover_opening ok,margin_opening ok,trace ok,private_records ok,
    quantities ok,(conversion ok).2.1⟩

end SoraSwap.CodeC10MoveOpeningChecks

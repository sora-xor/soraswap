/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveStatePrivacy
import SoraSwap.CodeC10MoveOpeningChecks

/-! A synthetic margin opening with a staged collateral write. Vary the
    unrelated cover record, conversion function and vault payload.
    Removing the vault changes the decision. -/
namespace SoraSwap.CodeC10MoveStatePrivacyChecks
open CodeC10MoveStatePrivacy
open CodeC10MoveOpeningChecks (blank market margin configured collateral vault)
open CodeC10MoveOpening (verify exact_check)
open CodeC10MoveEvidence (Data build openRow)
open CodeMoveStorage (Snapshot location)
open CodeMoveOpening (keys staged)
open CodeC10Moves (Bundle)
open CodeC10Policy (Loaded)
open StateRoot (Bytes)
open StatePrincipals (assetRaw assetPath)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

variable {files : List Loaded}

def op := CodeMoveJournal.recorded margin
def name := margin.kind.name
def datum (s : Snapshot) : Data := ⟨margin.market,s,StatePoint.commitment none,configured,[]⟩

def changed (value : Bytes) :=
  {market with db := StateJournal.update market.db assetPath (some value),convert := fun _ => none}

theorem trusted (s : Snapshot) : Trusted (datum s) none :=
  ⟨by decide,by simp [datum,StateJournal.ConflictAt],rfl⟩

theorem addresses :
    location blank .collateral margin.market = some collateral ∧
    location blank .vault margin.market = some vault ∧
    collateral ≠ assetPath ∧ vault ≠ assetPath := by decide +kernel

theorem unchanged (value : Bytes) :
    ∀ f m, (f,m) ∈ keys margin → ∀ p, location market f m = some p →
      market.db p = (changed value).db p := by
  intro f m hit p pos
  change location blank f m = some p at pos
  simp [keys,margin] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    first | cases Option.some.inj (pos.symm.trans addresses.1)
          | cases Option.some.inj (pos.symm.trans addresses.2.1)
    simp [changed,StateJournal.update,addresses.2.2.1,addresses.2.2.2]

theorem fixed (ok : Bundle files) (value : Bytes) :
    openRow files name op (datum (changed value)) = some margin ∧
    Fixed files (datum market) (datum (changed value)) none margin := by
  have built : build name (datum market).market op = some margin := by decide +kernel
  have first : openRow files name op (datum market) = some margin :=
    opened.mpr ⟨built,(CodeC10MoveOpeningChecks.margin_opening ok).1⟩
  have reader : Settings market (changed value) margin := ⟨rfl,rfl,fun _ _ _ => rfl⟩
  have second : openRow files name op (datum (changed value)) = some margin :=
    (replace_snapshot ok built reader (unchanged value)).1.symm.trans first
  exact ⟨second,(deterministic ok (trusted market) (trusted (changed value)) rfl rfl
    reader first second).2⟩

def vaultStore (v : Bytes) : StatePoint.Store := some (.entry vault v)
def writes : List StateJournal.Event := [.set collateral assetRaw]
def snapshot (v : Bytes) := staged blank (vaultStore v) writes

theorem vault_contents (ok : Bundle files) (a b : Bytes) :
    Behavior files (snapshot a) (snapshot b) margin := by
  apply unused_state ok ⟨rfl,rfl,fun _ _ _ => rfl⟩
  intro f m hit p pos fresh
  simp [keys,margin] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases Option.some.inj (pos.symm.trans addresses.1)
    exact (fresh ⟨_,.head _,_,rfl⟩).elim
  · cases Option.some.inj (pos.symm.trans addresses.2.1)
    simp [Relevant,StatePoint.read,vaultStore,StateTree.Tree.read,StateTree.Tree.terminal]
  · cases Option.some.inj (pos.symm.trans addresses.1)
    exact (fresh ⟨_,.head _,_,rfl⟩).elim

theorem presence (ok : Bundle files) (value : Bytes) :
    verify files (snapshot value) margin = true ∧
    verify files (staged blank none writes) margin = false := by
  rw [(vault_contents ok value []).accepted]
  simp only [Bool.eq_false_iff,ne_eq,exact_check ok,CodeMoveSnapshot.Supports,margin]
  decide +kernel

def Examples (images : List Loaded) :=
  (∀ value, openRow images name op (datum (changed value)) = some margin ∧
    Fixed images (datum market) (datum (changed value)) none margin) ∧
  (∀ a b, Behavior images (snapshot a) (snapshot b) margin) ∧
  verify images (snapshot []) margin = true ∧ verify images (staged blank none writes) margin = false

theorem examples (ok : Bundle files) : Examples files :=
  ⟨fixed ok,vault_contents ok,presence ok []⟩

end SoraSwap.CodeC10MoveStatePrivacyChecks

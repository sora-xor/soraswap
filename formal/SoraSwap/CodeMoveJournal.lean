/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveHistory
import SoraSwap.CodeJournal

/-!
Read the accounts, asset and ledger units through the approved source
binding for a committed row. The row alone cannot identify a market or
recover the signed integer argument. Characterize exactly which choices
of those inputs and which host answers reproduce the committed payment.
-/
namespace SoraSwap.CodeMoveJournal
open CodeMoveSpec
open CodeMoveImage (Bundle)
open CodeMoveBatch (dispatch)
open CodeMoveCatalog (row key)
open CodePolicy (Loaded)
open Ledger (State Op Asset)
open CodeJournal (Witness)
open AssetOperands (fields)

variable {n : Nat} {files : List Loaded} {env : SourceBatch.Inputs n} {t : AssetIntent.Ticket}
  {i : Nat} {x : Loaded} {card : CodeCatalog.Card} {site : AssetPath.Site}
  {b : AssetBinding.Binding} {o : Op n} {auth : Ledger.Admit n} {s u : State n}

def recover (env : SourceBatch.Inputs n) (t : AssetIntent.Ticket) (i : Nat)
    (b : AssetBinding.Binding) (k : Kind) (market : String) (z : Int) : Option (Call n) := do
  let .account src ← CodeJournal.read env t i b "source" | none
  let .account dst ← CodeJournal.read env t i b "destination" | none
  let .asset a ← CodeJournal.read env t i b "asset_definition" | none
  let .quantity q ← CodeJournal.read env t i b "amount" | none
  return ⟨k,src,dst,a,q,market,z⟩

def Compatible (h : Host) (c : Call n) :=
  match c.kind with
  | .cover => c.source ≠ c.destination ∧ h.cover = c.asset
  | .options => c.source ≠ c.destination ∧ h.options = c.asset
  | .margin => h.asset c.market = true ∧ h.vault c.market = true ∧ h.market c.market = some c.asset
  | .perps => 0 < c.whole ∧ c.source ≠ c.destination ∧ h.convert c.whole = some c.quantity
  | _ => c.source ≠ c.destination

def recorded (c : Call n) : Op n :=
  ⟨c.asset,.transfer c.source c.destination c.quantity⟩

theorem matches_call (images : Bundle files) (h : Host) (c : Call n) (pos : 0 < c.quantity) :
    dispatch files h c = some [recorded c] ↔ Compatible h c := by
  rw [CodeMoveBatch.dispatched images]
  have iff : CodeMoveDecode.proposal h c = some [recorded c] ↔
      outcome h c = .send ∧ op h c = recorded c := by
    unfold CodeMoveDecode.proposal
    cases outcome h c <;> simp
  rw [iff,send_iff]
  cases k : c.kind <;> simp [op,selected,amount,recorded,Compatible,k,pos]
  case margin => cases h.market c.market <;> simp [and_assoc]
  case perps => cases h.convert c.whole <;> simp [and_assoc]

theorem recovered {src dst : Fin n} {a q : Nat}
    (w : Witness env t i x card site b ⟨a,.transfer src dst q⟩)
    (k : Kind) (market : String) (z : Int) :
    recover env t i b k market z = some ⟨k,src,dst,a,q,market,z⟩ := by
  rw [recover,CodeJournal.values w (slot := "source") (v := .account src) (by simp [fields]),
    CodeJournal.values w (slot := "destination") (v := .account dst) (by simp [fields]),
    CodeJournal.values w (slot := "asset_definition") (v := .asset a) (by simp [fields]),
    CodeJournal.values w (slot := "amount") (v := .quantity q) (by simp [fields])]
  rfl

structure Replay (files : List Loaded) (env : SourceBatch.Inputs n) (t : AssetIntent.Ticket)
    (i : Nat) (b : AssetBinding.Binding) (o : Op n) (auth : Ledger.Admit n)
    (s u : State n) (k : Kind) : Prop where
  cases : ∀ market z, ∃ c, recover env t i b k market z = some c ∧ c.kind = k ∧
    c.market = market ∧ c.whole = z ∧ recorded c = o ∧ 0 < c.quantity ∧
    ∀ h, (dispatch files h c = some [o] ↔ Compatible h c) ∧
      (Compatible h c → CodeMoveHistory.advance files auth h s c = some u)

theorem replay (images : Bundle files) (mem : x ∈ files) (w : Witness env t i x card site b o)
    (paid : Ledger.step auth s o = some u) (helper : CodeHelper.helper card = true) :
    ∃ k, row card = key k ∧ CodeMoveImage.Verified x.file k ∧ Replay files env t i b o auth s u k := by
  obtain ⟨k,atSite,image,_⟩ := CodeMoveCatalog.covered images mem w.selected.site.member helper
  refine ⟨k,atSite,image,⟨fun market z => ?_⟩⟩
  have kind : AssetTrace.kind o.action = .transfer :=
    w.selected.ledger.symm.trans (congrArg (fun r => r.2.2.2.1) atSite)
  obtain ⟨a,act⟩ := o
  cases act <;> try contradiction
  case transfer src dst q =>
    let c : Call n := ⟨k,src,dst,a,q,market,z⟩
    have pos : 0 < q := by
      have allow := paid
      simp [Ledger.step,Ledger.allowed] at allow
      exact allow.1.2.2.1
    refine ⟨c,recovered w k market z,rfl,rfl,rfl,rfl,pos,fun h => ?_⟩
    have eq := matches_call images h c pos
    refine ⟨eq,fun yes => ?_⟩
    rw [CodeMoveHistory.advance,eq.mpr yes]
    change (Ledger.step auth s ⟨a,.transfer src dst q⟩).bind _ = _
    rw [paid]
    rfl

end SoraSwap.CodeMoveJournal

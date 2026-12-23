/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverHistory

/-! Mixed histories from the empty book. Every payment uses compiled
frames. Between payments we admit only the accounting model's observation
and expiry transitions, under its oracle, authorization and clock
assumptions. This does not certify the oracle or the tick scheduler. -/
namespace SoraSwap.CodeCoverSession
open CodeCoverInputs (Definition Accurate)
open CodeCoverGate (Permit route)
open CodeCoverHistory (Snapshot Coherent)
open CodePolicy (Loaded)
open CoverExecution (State Config Controls Call Sound History Preserved)
open CoverExecution.Projection (execute initial lookup)
open AssetAccess (Entry)
open CodeImage (File)

structure Request (n : Nat) where
  controls : Controls n
  auth : Ledger.Admit n
  actor : Fin n
  now : Nat
  call : Call n

variable {n : Nat}

def manager (c : Config n) (r : Request n) : CoverPosted.Manager n :=
  ⟨CodeCoverBlocks.owner,c,r.controls,fun _ => r.now⟩

def attempt (file : File) (entries : List Entry) (permit : Permit n) (g : Definition)
    (c : Config n) (s : Snapshot n) (r : Request n) : Option (Snapshot n) :=
  match route r.call with
  | some method =>
    (CodeCoverGate.invoke file entries permit g (manager c r) r.auth s.1 s.2 r.actor r.now
      method r.call).map fun receipt => (receipt.after,receipt.table)
  | none =>
    (execute c r.controls r.auth s.1 r.actor r.now r.call).map fun v =>
      (v,CodeCoverLive.update s.2 s.1 r.call)

def commit (file : File) (entries : List Entry) (permit : Permit n) (g : Definition)
    (c : Config n) (s : Snapshot n) (r : Request n) :=
  (attempt file entries permit g c s r).getD s

def run (file : File) (entries : List Entry) (permit : Permit n) (g : Definition)
    (c : Config n) (s : Snapshot n) := List.foldl (commit file entries permit g c) s

def opening (l : Ledger.State n) : Snapshot n := (initial l,CodeCoverLive.empty)

variable {image : Loaded} {entries : List Entry} {files : List Loaded} {g : Definition}
  {c : Config n} {permit : Permit n} {s t : Snapshot n} {r : Request n}

theorem rollback (fail : attempt image.file entries permit g c s r = none) :
    commit image.file entries permit g c s r = s := by simp [commit,fail]

variable (bundle : CodeCoverImage.Bundle files entries) (h : CodeCoverImage.Checked image)
  (acc : Accurate g c)
include bundle h acc

theorem transition (ok : Coherent s) (ran : attempt image.file entries permit g c s r = some t) :
    execute c r.controls r.auth s.1 r.actor r.now r.call = some t.1 ∧
    t.2 = CodeCoverLive.update s.2 s.1 r.call ∧
    ∀ m, route r.call = some m → permit r.actor m .assetOps = true := by
  unfold attempt at ran
  split at ran
  · rename_i m kind
    obtain ⟨receipt,success,rfl⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨_,grant,_,executed,table,_⟩ :=
      (CodeCoverGate.accepted bundle h (c := manager c r) acc ok.1 ok.2).mp success
    exact ⟨executed,table,by simp [kind,grant]⟩
  · rename_i kind
    obtain ⟨v,success,rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨success,rfl,by simp [kind]⟩

theorem history (ok : Coherent s) {u : State n} (earlier : History c u s.1)
    (permit : Permit n) (rs : List (Request n)) :
    let v := run image.file entries permit g c s rs
    Coherent v ∧ History c u v.1 := by
  induction rs generalizing s with
  | nil => exact ⟨ok,earlier⟩
  | cons r rs ih =>
    rw [run,List.foldl_cons,commit]
    cases ran : attempt image.file entries permit g c s r with
    | none => exact ih ok earlier
    | some t =>
      obtain ⟨exec,table,_⟩ := transition bundle h acc ok ran
      have coherent : Coherent t := by
        unfold Coherent
        rw [table]
        exact CodeCoverLive.preserved ok.1 ok.2 exec
      have past := earlier.next r.controls r.auth r.actor r.now r.call
      rw [CoverExecution.Projection.applyCall,exec,Option.getD_some] at past
      exact ih coherent past

theorem accounting {l : Ledger.State n} (backed : Ledger.Backed l) (permit : Permit n)
    (rs : List (Request n)) :
    let v := run image.file entries permit g c (opening l) rs
    Coherent v ∧ History c (initial l) v.1 ∧ Preserved c (initial l) v.1 := by
  obtain ⟨dense,indexed,_⟩ := CodeCoverLive.initialized l
  obtain ⟨table,past⟩ := history bundle h acc (s := opening l) ⟨dense,indexed⟩ .start permit rs
  exact ⟨table,past,CoverExecution.accounting (CoverExecution.initialized c backed) past⟩

theorem terminal {id : Nat} {push : Bool} (ok : Coherent s) (safe : Sound c s.1)
    (task : r.call = .claim id push) (ran : attempt image.file entries permit g c s r = some t)
    (later : List (Request n)) (again : Request n) (other : Bool) (retry : again.call = .claim id other) :
    attempt image.file entries permit g c
      (run image.file entries permit g c t later) again = none := by
  obtain ⟨exec,table,_⟩ := transition bundle h acc ok ran
  have coherent : Coherent t := by
    unfold Coherent
    rw [table]
    exact CodeCoverLive.preserved ok.1 ok.2 exec
  obtain ⟨final,past⟩ := history bundle h acc coherent .start permit later
  rw [task] at exec
  cases out : attempt image.file entries permit g c (run image.file entries permit g c t later) again with
  | none => rfl
  | some v =>
    have paid := (transition bundle h acc final out).1
    rw [retry,CoverExecution.no_replay safe exec past] at paid
    contradiction

theorem origin {l : Ledger.State n} {id : Nat} {push : Bool}
    (backed : Ledger.Backed l) (rs : List (Request n))
    (prior : run image.file entries permit g c (opening l) rs = s)
    (task : r.call = .claim id push) (ran : attempt image.file entries permit g c s r = some t) :
    ∃ x before after cfg policy o a,
      lookup s.1 id = some x ∧ CoverExecution.Reports c id x ∧
      History c (initial l) before ∧ lookup before id = some a ∧
      execute c cfg policy before cfg.oracle x.ready (.observe id o) = some after ∧
      History c after s.1 ∧ CoverExecution.Projection.accepted cfg cfg.oracle x.ready a o ∧
      CoverExecution.Projection.mature cfg a o ∧ x.track.armed = true ∧
      x.opened < x.track.start ∧ x.track.start ≤ x.opened + x.terms.term ∧
      x.track.count ≥ x.terms.required ∧ x.track.elapsed ≥ x.terms.duration ∧
      x.track.last = (x.track.start : Int) + x.track.elapsed ∧
      CoverExecution.Payment c s.1 c.vault x.owner x.terms.payout t.1.ledger := by
  subst s
  obtain ⟨ok,past,_⟩ := accounting bundle h acc backed permit rs
  have exec := (transition bundle h acc ok ran).1
  rw [task] at exec
  exact CoverExecution.payout_origin past exec

end SoraSwap.CodeCoverSession

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePublicFrame

/-!
What an observer of the successful principal calls can learn. Recover
the ordered ledger operations and, given the initial state, all modeled
balances, supplies and issuance policies. Replaying already committed
rows is an observation function. It is never an authorization procedure.
-/
namespace SoraSwap.CodePublicLog
open CodePublicFrame (Packet Reader Names reader Matches Canonical extra render recover)
open MultiSigner (Step Row ledger journal)
open Ledger (Op State run)
open AssetTrace (execute)
open AssetInstruction (Resolution)
open CodeEvents (Event observed)

variable {n : Nat} {p : SignerTimeline.Population} {α : Type}
  {xs : List (Step p n)} {s t : State n} {ops more : List (Op n)}
  {ρ σ : Resolution n} {frames other : List Packet} {names : Names n}

inductive Recording (ρ : Resolution n) : List (Op n) → List Packet → Prop
  | nil : Recording ρ [] []
  | cons {o f os fs} : Matches ρ o f → Recording ρ os fs → Recording ρ (o::os) (f::fs)

def Normal (names : Names n) (ρ : Resolution n) (ops : List (Op n)) (frames : List Packet) :=
  ∀ pair ∈ ops.zip frames, Canonical ρ names pair.1 pair.2

def decode (r : Reader n) (frames : List Packet) := frames.mapM (recover r)

theorem recoverAll (log : Recording ρ ops frames) : decode (reader ρ) frames = some ops := by
  unfold decode
  induction log with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons,(CodePublicFrame.read h).1,ih]

theorem canonical (log : Recording ρ ops frames) (normal : Normal names ρ ops frames) :
    List.zipWith (render names) ops (frames.map extra) = frames := by
  induction log with
  | nil => rfl
  | cons h _ ih =>
    have word := (CodePublicFrame.read h).2 names (normal _ List.mem_cons_self)
    have tail := ih fun pair used => normal pair (List.mem_cons_of_mem _ used)
    simp only [List.map_cons,List.zipWith_cons_cons,word,tail]

theorem exact (left : Recording ρ ops frames) (right : Recording σ more other)
    (same : reader ρ = reader σ) (a : Normal names ρ ops frames) (b : Normal names σ more other) :
    frames = other ↔ ops = more ∧ frames.map extra = other.map extra := by
  constructor
  · intro eq
    have read := recoverAll left
    rw [same,eq,recoverAll right] at read
    exact ⟨Option.some.inj read.symm,congrArg _ eq⟩
  · rintro ⟨rfl,extras⟩
    exact (canonical left a).symm.trans (by rw [extras,canonical right b])

/-- This observer checks the arithmetic and policy of the disclosed
    operations, with no access to the signers' admission predicates. -/
def replay (s : State n) := run (fun _ _ => true) s

def reconstruct (r : Reader n) (s : State n) (frames : List Packet) :=
  (decode r frames).bind (replay s)

theorem forget {auth : Ledger.Admit n} (ok : run auth s ops = some t) :
    replay s (ops ++ more) = replay t more := by
  induction ops generalizing s with
  | nil => simp [run] at ok; rw [ok,List.nil_append]
  | cons o tail ih =>
    rw [run] at ok
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    have equal : Ledger.step (fun _ _ => true) s o = some u := by
      simp [Ledger.step] at step ⊢
      exact ⟨step.1.2,step.2⟩
    rw [replay,List.cons_append,run,equal,Option.bind_some]
    exact ih rest

theorem posted (s : State n) (xs : List (Step p n)) :
    replay s ((journal s xs).map Row.op) = some (ledger s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x tail ih =>
    cases x with
    | observe => exact ih s
    | invoke call =>
      have next : ledger s (.invoke call :: tail) =
          ledger (Ledger.commit call.inv.auth s call.inv.ops) tail := rfl
      rw [next,journal]
      cases result : run call.inv.auth s call.inv.ops with
      | none => simpa [Ledger.commit,result] using ih s
      | some u =>
        simp only [Ledger.commit,result,Option.getD_some,List.map_append,
          List.map_map,Function.comp_def]
        change replay s (call.inv.ops.map id ++ _) = _
        rw [List.map_id]
        rw [forget result]
        exact ih u

def Captured (ρ : Resolution n) (s : State n) (xs : List (Step p n)) (events : List (Event α String)) :=
  Recording ρ ((journal s xs).map Row.op) (events.map observed)

theorem balances {events : List (Event α String)} (captured : Captured ρ s xs events) :
    reconstruct (reader ρ) s (events.map observed) = some (ledger s xs) := by
  rw [reconstruct,recoverAll captured,Option.bind_some,posted]

theorem changes {p' : SignerTimeline.Population} {ys : List (Step p' n)} {β : Type}
    {first : List (Event α String)} {second : List (Event β String)}
    (left : Captured ρ s xs first) (right : Captured σ s ys second)
    (same : reader ρ = reader σ) (changed : ledger s xs ≠ ledger s ys) :
    first.map observed ≠ second.map observed := by
  intro eq
  have h := balances left
  rw [same,eq,balances right] at h
  exact changed (Option.some.inj h.symm)

/-- Secrets can influence the whole trace, including count and order.
    For canonical identities and fixed dictionaries the complete test
    includes the scope and registration metadata visible to the host. -/
theorem independent {Secret : Type} (histories : Secret → List (Step p n))
    (calls : Secret → List (Event α String))
    (captured : ∀ k, Captured ρ s (histories k) (calls k))
    (normal : ∀ k, Normal names ρ ((journal s (histories k)).map Row.op) ((calls k).map observed)) :
    (∀ i j, (calls i).map observed = (calls j).map observed) ↔
    (∀ i j, (journal s (histories i)).map Row.op = (journal s (histories j)).map Row.op ∧
      ((calls i).map observed).map extra = ((calls j).map observed).map extra) :=
  ⟨fun h i j => (exact (captured i) (captured j) rfl (normal i) (normal j)).mp (h i j),
   fun h i j => (exact (captured i) (captured j) rfl (normal i) (normal j)).mpr (h i j)⟩

end SoraSwap.CodePublicLog

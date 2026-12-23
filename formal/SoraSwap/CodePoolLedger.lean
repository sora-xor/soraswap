/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolExecution
import SoraSwap.CodeRouteLedger

/-!
Decode both transfer instructions from the pool receipt. The modeled
transaction commits the ordered reserve updates only when all ledger
instructions succeed. Addresses must resolve to in-range account slots.
-/
namespace SoraSwap.CodePoolLedger
open CodePolicy (Loaded)
open CodeImage (File)
open CodePoolBundle (Checked)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodePoolExecution (Snapshot submit receipt)
open CodePoolEval (Receipt)
open CodePoolWalk (trace)
open CodeRouteLedger (account account_val)
open SwapIntent (Venue)
open SwapExecution (execute posted Write)
open Ledger (State Op Admit)

variable {n : Nat} {x : Loaded} {v : Venue n} {e : Inputs} {i : Fin n}
  {q m used paid : Nat} {full : Bool}

structure Plan (n : Nat) where
  result : Nat
  writes : List Write
  ops : List (Op n)

def decode (n : Nat) (handle : Trace → Nat) (t : Trace) (r : Receipt) : Option (Plan n) := do
  let [out] := r.values | none
  let [.fills id,.transfer 4310 src dst a u,.transfer 4310 vault recipient b p] :=
    r.actions | none
  guard (id = handle t ∧ dst = vault ∧ src = recipient ∧ p = out)
  let fromId ← account n src
  let toId ← account n dst
  return ⟨out,t.changes,[⟨a,.transfer fromId toId u⟩,⟨b,.transfer toId fromId p⟩]⟩

def prepare (f : File) (e : Inputs) (v : Venue n) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) : Option (Plan n) := do
  let r ← submit f e v handle q m full
  let t ← CodePoolWalk.simulate f v.pool q
  decode n handle t r

def plan (v : Venue n) (i : Fin n) (q : Nat) (a : Nat × Nat) : Plan n :=
  ⟨a.2,posted v.pool q,IndexedSwap.transfers v.input v.output i v.vault i a.1 a.2⟩

theorem decoded (v : Venue n) (i : Fin n) (q : Nat) (pair : Nat × Nat) (handle : Trace → Nat) :
    decode n handle (trace v.pool q) (receipt v i (handle (trace v.pool q)) pair) =
      some (plan v i q pair) := by
  simp [decode,receipt,guard,account_val,plan,IndexedSwap.transfers,trace,CodeBinWalk.model,posted]

theorem prepared (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) :
    prepare x.file e v handle q m full = (execute v.pool q m full).map (plan v i q) := by
  unfold prepare
  rw [CodePoolExecution.executed image snap]
  cases status : execute v.pool q m full with
  | none => rfl
  | some pair =>
    obtain ⟨u,r⟩ := pair
    have good := CodePoolWalk.exact image e snap.links handle q m full
    rw [status,Option.map_some,CodePoolDebit.attach] at good
    have same := (CodePoolWalk.paid image e snap.links handle _ _ _ _ _ _ good).1
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,same,decoded]

def commit (auth : Admit n) (l : State n) (writes : List Write) (proposal : Option (Plan n)) :=
  ((proposal.bind fun a =>
    (Ledger.run auth l a.ops).map fun z => (z,writes ++ a.writes))).getD (l,writes)

theorem atomic (auth : Admit n) (l : State n) (writes : List Write) (a : Plan n) :
    commit auth l writes (some a) =
      ((Ledger.run auth l a.ops).map fun z => (z,writes ++ a.writes)).getD (l,writes) := by
  rfl

theorem rejected (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (auth : Admit n) (l : State n) (writes : List Write)
    (fail : execute v.pool q m full = none) :
    commit auth l writes (prepare x.file e v handle q m full) = (l,writes) := by
  rw [prepared image snap,fail]
  rfl

theorem reverted (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (auth : Admit n) (l : State n) (writes : List Write)
    (ok : execute v.pool q m full = some (used,paid))
    (fail : Ledger.run auth l (IndexedSwap.transfers v.input v.output i v.vault i used paid) = none) :
    commit auth l writes (prepare x.file e v handle q m full) = (l,writes) := by
  rw [prepared image snap,ok,Option.map_some,atomic,plan]
  simp only [fail,Option.map_none,Option.getD_none]

end SoraSwap.CodePoolLedger

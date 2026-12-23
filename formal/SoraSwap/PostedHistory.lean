/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermit
import SoraSwap.AssetSignatures

/-!
Chronological input to product checks. A posted batch omits the host's
admission function. At every accepted position the ledger proof uses
the original function, including all earlier successful instructions.
-/
namespace SoraSwap.PostedHistory
open MultiSigner (Call Step Directory ledger)
open SignerAudit (inputs)
open SignerTimeline (Population)
open CanonicalRequest (Request Bytes)
open AssetPermit (Approval Issued matchesRequest)
open AssetInstruction (Resolution)

structure Batch (n : Nat) where
  name : String
  tag : Option (Nat × Request)
  ops : List (Ledger.Op n)

variable {n : Nat} {p : Population} {s t : Ledger.State n}
  {xs l r : List (Step p n)} {x : Call n}

def batch (x : Call n) : Batch n :=
  ⟨x.inv.entry.name,x.tag.map (fun (k,r) => (k,r.val)),x.inv.ops⟩

def posted (s : Ledger.State n) (xs : List (Step p n)) :=
  (EffectAudit.batches s (inputs xs)).map batch

theorem append (s : Ledger.State n) (l r : List (Step p n)) :
    posted s (l ++ r) = posted s l ++ posted (ledger s l) r := by
  rw [posted,EffectAudit.append,List.map_append]; rfl

theorem occurrence (split : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    posted s xs = posted s l ++ batch x :: posted t r := by
  rw [split,append]
  change _ ++ (EffectAudit.batches _ (.invoke x :: inputs r)).map batch = _
  simp [EffectAudit.batches,ran,active,posted]

structure Policy (n : Nat) where
  network : Bytes
  users : Directory
  resolve : Resolution n
  approvals : List (Approval n)

def lookup (d : Policy n) (b : Batch n) : Option (Approval n) := do
  let (k,req) ← b.tag
  let [a] := d.approvals.filter (matchesRequest k req) | none
  if a.ticket.signature.root = b.name ∧
     AssetPermit.compile d.network d.users AssetSignatures.all d.resolve a = some b.ops
    then some a else none

def Approved (d : Policy n) (b : Batch n) (a : Approval n) : Prop :=
  ∃ k req, b.tag = some (k,req) ∧ a.ticket.signature.root = b.name ∧
    Issued d.network d.users AssetSignatures.all d.resolve d.approvals k req b.ops a

theorem lookup_iff {d : Policy n} {b : Batch n} {a : Approval n} :
    lookup d b = some a ↔ Approved d b a := by
  constructor
  · intro h
    obtain ⟨⟨k,req⟩,tag,rest⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at rest
    split at rest
    · rename_i y sole
      split at rest
      · rename_i ok
        cases rest
        obtain ⟨valid,issued⟩ := AssetPermit.compile_iff.mp ok.2
        exact ⟨k,req,tag,ok.1,sole,valid,issued⟩
      · contradiction
    · contradiction
  · rintro ⟨k,req,tag,name,issued⟩
    have eq := AssetPermit.compile_iff.mpr ⟨issued.valid,issued.issued⟩
    simp [lookup,tag,issued.sole,name,eq]

variable {α : Type} {f : α → Batch n → Option α} {a z : α}

def scan (f : α → Batch n → Option α) (start : α) : List (Batch n) → Option α
  | [] => some start
  | b :: bs => (f start b).bind fun u => scan f u bs

theorem scan_append (f : α → Batch n → Option α) (start : α) (bs cs : List (Batch n)) :
    scan f start (bs ++ cs) = (scan f start bs).bind (fun u => scan f u cs) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append,scan]
    cases f start b with
    | none => rfl
    | some u => exact ih u

theorem cut (ok : scan f a (posted s xs) = some z) (split : xs = l ++ r) :
    ∃ u, scan f a (posted s l) = some u ∧ scan f u (posted (ledger s l) r) = some z := by
  rw [split,append,scan_append] at ok
  exact Option.bind_eq_some_iff.mp ok

theorem atCall (ok : scan f a (posted s xs) = some z) (split : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    ∃ u v, scan f a (posted s l) = some u ∧ f u (batch x) = some v ∧
      scan f v (posted t r) = some z := by
  rw [occurrence split ran active,scan_append] at ok
  obtain ⟨u,h,h'⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,step,tail⟩ := Option.bind_eq_some_iff.mp h'
  exact ⟨u,v,h,step,tail⟩

/-- Induction over a complete execution, ignoring observations, empty
    calls and refused batches only when their ledger effect is empty. -/
theorem preserves (P : α → Ledger.State n → Prop)
    (advance : ∀ u v (x : Call n) s t, P u s → x.inv.ops ≠ [] →
      Ledger.run x.inv.auth s x.inv.ops = some t → f u (batch x) = some v → P v t)
    (initial : P a s) (ok : scan f a (posted s xs) = some z) : P z (ledger s xs) := by
  induction xs generalizing a s with
  | nil => cases ok; exact initial
  | cons y ys ih =>
    cases y with
    | observe e =>
      apply ih initial
      cases e with
      | send j event => cases event <;> exact ok
      | _ => exact ok
    | invoke x =>
      change scan f a ((EffectAudit.batches s (.invoke x :: inputs ys)).map batch) = _ at ok
      change P z (ledger (Ledger.commit x.inv.auth s x.inv.ops) ys)
      simp only [Ledger.commit]
      rw [EffectAudit.batches] at ok
      cases ran : Ledger.run x.inv.auth s x.inv.ops with
      | none =>
        rw [ran] at ok
        exact ih initial ok
      | some t =>
        by_cases empty : x.inv.ops = []
        · rw [empty,Ledger.run] at ran
          cases ran
          simp only [empty,Ledger.run,List.isEmpty_nil,ite_true] at ok
          exact ih initial ok
        · simp only [ran,List.isEmpty_iff,empty,ite_false,List.map_cons,scan] at ok
          obtain ⟨v,step,rest⟩ := Option.bind_eq_some_iff.mp ok
          exact ih (advance a v x s t initial empty ran step) rest

end SoraSwap.PostedHistory

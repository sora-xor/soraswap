/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchFrame

/-!
One input format for all successful, nonempty principal calls. Require a
pre-call book exactly for the product branches. A matching product book
is checked by its own posted transition, independently of the source
prediction. The caller authenticates its origin and freshness.
-/
namespace SoraSwap.BranchReceipt
open BranchFrame (Frame routes program Applied)
open BranchDirect (Ready direct unique)
open SiteCandidates (Context candidates forget)
open SourceBatch (Inputs)
open RequestBook (Ticket)
open Ledger (Op)
open PostedHistory (Policy Batch lookup)
open AssetAccess (Entry)
open AssetPath (Rule)

abbrev Frames (n : Nat) := Ticket → Option (Frame n)

def calculate {n : Nat} (e : Context n) (key : Ticket) (input : Option (Frame n)) := do
  let t ← WriterBody.restore e.users key.1 key.2
  let name := t.signature.root
  match input with
  | none => if direct name then unique e key else none
  | some f =>
    if !direct name && decide (routes.lookup name = some (program f).kind)
    then BranchFrame.quote f e key else none

def Valid {n : Nat} (d : Policy n) (b : Batch n) : Option (Frame n) → Prop
  | none => direct b.name = true
  | some f => direct b.name = false ∧ routes.lookup b.name = some (program f).kind ∧ Applied f d b

variable {n : Nat} {key : Ticket} {e : Context n} {env : Inputs n} {f : Frame n}
  {input : Option (Frame n)} {ops : List (Op n)} {b : Batch n} {d : Policy n}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}

theorem sound (ok : calculate e key input = some ops) :
    ops ≠ [] ∧ ops ∈ candidates e key.1 key.2 := by
  obtain ⟨t,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  cases input with
  | none =>
    change (if direct t.signature.root then unique e key else none) = _ at hit
    split at hit
    · have good := BranchDirect.unique_iff.mp hit
      exact ⟨good.2.1,good.1⟩
    contradiction
  | some f =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hit
    split at hit
    · obtain ⟨⟨xs,z⟩,yes,eq⟩ := Option.map_eq_some_iff.mp hit
      change xs = ops at eq
      subst xs
      have paid := (BranchReplay.accepted.mp yes).2
      exact ⟨paid.1,SiteCandidates.range.mpr paid.2⟩
    contradiction

theorem decision (ready : Ready env.model.entries env.model.table env.model.functions)
    (users : env.users = d.users) (resolve : env.resolve = d.resolve)
    (ok : SourceAudit.Agrees env b) (active : b.ops ≠ [])
    {a : AssetPermit.Approval n} (approved : lookup d b = some a)
    (tag : b.tag = some key) :
    calculate (forget env) key input = some b.ops ↔ Valid d b input := by
  obtain ⟨j,q,id,paid,calculated⟩ := ok
  have eq : key = (j,q) := Option.some.inj (tag.symm.trans id)
  subst key
  obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp calculated
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp rest
  have name : t.signature.root = b.name := congrArg Batch.name (Option.some.inj hit)
  have restored : WriterBody.restore (forget env).users j q = some t := read
  cases input with
  | none =>
    simp only [calculate,restored,Option.bind_eq_bind,Option.bind_some,Valid]
    split
    · rename_i yes
      exact iff_of_true (BranchDirect.forced ready paid active read yes) (name ▸ yes)
    rename_i no
    simp [← name,no]
  | some f =>
    simp only [calculate,restored,Option.bind_eq_bind,Option.bind_some,Valid,name,
      Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    split
    · rename_i mode
      rw [BranchFrame.exact mode.2 users resolve approved tag]
      exact ⟨fun h => ⟨mode.1,mode.2,h.1⟩,fun h => ⟨h.2.2,active,SiteCandidates.included paid⟩⟩
    grind

theorem inventory (ok : PathCounts.Checked entries table) (live : AssetPath.Live entries table)
    {entry : Entry} (mem : entry ∈ entries) (write : ∃ op, AssetAccess.Reach entry.plan op) :
    direct entry.name = false ↔ ∃ family, routes.lookup entry.name = some family := by
  apply BranchFrame.classified
  rw [← PathCensus.listed ok]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨mem,(PathCensus.reach_iff ok live mem).mpr write⟩,rfl⟩,rfl⟩

end SoraSwap.BranchReceipt

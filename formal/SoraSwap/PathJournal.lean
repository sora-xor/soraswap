/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathDisclosure
import SoraSwap.AssetHistory
import SoraSwap.SourceValidity

/-!
Lift the exact count and ordering checks to request predictions and
the committed journal, including rollbacks. Retain the asset and
account equations for each committed batch.
-/
namespace SoraSwap.PathJournal
open AssetAccess (Entry Op)
open AssetPath (Rule Observation views kinds)
open AssetTrace (Invocation kind execute)
open AssetHistory (journal Reconciled)
open PathCounts (Checked permits expected)
open PathDisclosure (Mark disclose restore)

variable {n : Nat} {entries : List Entry} {table : List Rule} {s t : Ledger.State n}
  {xs l tail : List (Invocation n)} {x : Invocation n} {ops : List (Ledger.Op n)}
  {auth : Ledger.Admit n}

def record (s : Ledger.State n) (xs : List (Invocation n)) := (views s xs).map disclose

def expand (ms : List (String × Mark)) :=
  ms.flatMap fun p => (restore p.1 p.2).map (p.1, ·)

def label (v : Entry × Ledger.Op n) := (v.1.name,kind v.2.action)

theorem flattened (s : Ledger.State n) (xs : List (Invocation n)) :
    (views s xs).flatMap (fun v => v.2.map (v.1.name, ·)) = (journal s xs).map label := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases run : Ledger.run x.auth s x.ops with
    | none => simpa [views,AssetPath.posted,journal,Ledger.commit,run] using ih s
    | some u =>
      simp [views,AssetPath.posted,journal,Ledger.commit,run,ih,kinds,List.map_map,Function.comp_def,
        label]

theorem reconstruct (c : Checked entries table) (pass : AssetPath.audit table s xs = true) :
    expand (record s xs) = (journal s xs).map label := by
  have reviewed := (Bool.and_eq_true_iff.mp pass).2
  rw [← PathReceipt.equivalent c] at reviewed
  rw [← flattened,expand,record,List.flatMap_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v mem
  have ok := PathDisclosure.shape (List.all_eq_true.mp reviewed v mem)
  simp [disclose,PathDisclosure.roundtrip ok]

theorem count (s : Ledger.State n) (xs : List (Invocation n)) :
    ((record s xs).map (fun v => v.2.1)).sum = (journal s xs).length := by
  rw [← List.length_map (f := label),← flattened,List.length_flatMap]
  simp [record,List.map_map,Function.comp_def,disclose,PathDisclosure.code,PathDisclosure.mark]

theorem unchanged (run : Ledger.run auth s ops = some t)
    (transfers : ∀ op ∈ kinds ops, op = .transfer) :
    t.supply = s.supply ∧ t.policy = s.policy := by
  induction ops generalizing s with
  | nil => cases Option.some.inj run; exact ⟨rfl,rfl⟩
  | cons o ops ih =>
    obtain ⟨u,step,later⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨supply,pol⟩ := ih later (fun op mem => transfers op (.tail _ mem))
    have k := transfers _ List.mem_cons_self
    obtain ⟨a,action⟩ := o
    cases action <;> try contradiction
    rw [supply,pol]
    have eq := (Ledger.exact_step step).2.2
    have own := Ledger.transfer_policy step
    constructor
    · funext coin
      by_cases same : coin = a
      · subst coin; exact eq
      · exact (Ledger.frame step coin same).2.1
    · funext coin
      by_cases same : coin = a
      · subst coin; exact own
      · exact (Ledger.frame step coin same).1

structure Batch (s t : Ledger.State n) (x : Invocation n) : Prop where
  size : PathIntervals.Has (expected x.entry.name) x.ops.length
  shape : AssetPath.Shape x.entry.name (kinds x.ops)
  accounts : ∀ coin, Reconciled coin s t (x.ops.map (x.entry, ·))
  transfers : AssetPath.policy x.entry.name = none → t.supply = s.supply ∧ t.policy = s.policy

theorem batch (c : Checked entries table) (pass : AssetPath.audit table s xs = true)
    (split : xs = l ++ x :: tail) (run : Ledger.run x.auth (execute s l) x.ops = some t) :
    Batch (execute s l) t x := by
  obtain ⟨size,shape⟩ := PathCounts.permits_iff.mp (PathReceipt.success c pass split run)
  rw [kinds,List.length_map] at size
  refine ⟨size,shape,fun _ => AssetHistory.batch x.entry run,?_⟩
  intro regular
  rw [AssetPath.Shape,regular] at shape
  exact unchanged run shape

theorem predict {fs : List AssetBinding.Function} {env : SourceBatch.Inputs n}
    {k : Nat} {req : CanonicalRequest.Request}
    (c : Checked entries table) (source : SourceValidity.Checked entries table fs)
    (e : env.model.entries = entries) (eq : env.model.table = table)
    (f : env.model.functions = fs) (ok : SourceBatch.predict env k req = some ops) :
    ∃ t r, SourceValidity.Result env k req ops t r ∧
      permits t.signature.root (kinds ops) = true ∧
      PathIntervals.Has (expected t.signature.root) ops.length := by
  obtain ⟨t,r,result⟩ := source env e eq f k req ops ok
  have found := result.parsed.found
  rw [eq] at found
  have accepted := (c.exact (ops := kinds ops) found).mp
    ((AssetPath.accepts_iff ..).mpr ⟨_,result.parsed.runs,result.order.symm⟩)
  rw [result.parsed.name] at accepted
  have len := (PathCounts.permits_iff.mp accepted).1
  rw [kinds,List.length_map] at len
  exact ⟨t,r,result,accepted,len⟩

end SoraSwap.PathJournal

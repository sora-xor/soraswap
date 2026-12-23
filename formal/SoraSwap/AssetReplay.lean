/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignedHistory

/-!
Offline reconstruction of committed principal changes. The journal keeps
order and multiplicity. Replay uses the ledger's arithmetic and policy
checks. It assumes the rows were already admitted and cannot authenticate
a supplied journal. The origin proof below uses the original invocations.
-/
namespace SoraSwap.AssetReplay

open AssetAccess (Entry approved)
open AssetTrace (Invocation execute Mapped Attributed)
open AssetHistory (Journal journal Reconciled)
open Ledger (State Backed)

variable {n : Nat} {s u t : State n} {left right : Journal n} {e : Entry}
  {op : Ledger.Op n} {ops : List (Ledger.Op n)} {auth : Ledger.Admit n}

def replay (s : State n) (rows : Journal n) : Option (State n) :=
  Ledger.run (fun _ _ => true) s (rows.map Prod.snd)

theorem cons (s : State n) (e : Entry) (op : Ledger.Op n) (tail : Journal n) :
    replay s ((e,op) :: tail) =
      (Ledger.step (fun _ _ => true) s op).bind (fun u => replay u tail) := rfl

theorem append (s : State n) (left right : Journal n) :
    replay s (left ++ right) = (replay s left).bind (fun u => replay u right) := by
  induction left generalizing s with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨e,op⟩ := row
    simp only [List.cons_append,cons]
    cases Ledger.step (fun _ _ => true) s op with
    | none => rfl
    | some u => exact ih u

private theorem admitted (ok : Ledger.step auth s op = some t) :
    Ledger.step (fun _ _ => true) s op = some t := by
  have grant := (Ledger.exact_step ok).1
  unfold Ledger.step at ok ⊢
  rw [grant] at ok
  exact ok

private theorem batch (e : Entry) (ok : Ledger.run auth s ops = some t) :
    replay s (ops.map (e, ·)) = some t := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op rest ih =>
    obtain ⟨u,step,more⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.map_cons,cons,admitted step]
    exact ih more

theorem reconstruct (s : State n) (xs : List (Invocation n)) :
    replay s (journal s xs) = some (execute s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [journal,execute,Ledger.commit]
    cases run : Ledger.run x.auth s x.ops with
    | none => exact ih s
    | some t =>
      rw [append,batch x.entry run]
      exact ih t

/-- The same opening state and ordered principal instructions uniquely
    determine all balances, supplies and issuance policies. Tags, entry
    labels and failed batches can differ. -/
theorem deterministic {xs ys : List (Invocation n)}
    (same : (journal s xs).map Prod.snd = (journal s ys).map Prod.snd) :
    execute s xs = execute s ys := by
  apply Option.some.inj
  rw [← reconstruct s xs, ← reconstruct s ys]
  unfold replay
  rw [same]

theorem reconciles {rows : Journal n} (ok : replay s rows = some t) :
    (Backed s → Backed t) ∧ ∀ a, Reconciled a s t rows := by
  induction rows generalizing s with
  | nil =>
    cases ok
    exact ⟨id, fun _ => AssetHistory.empty ..⟩
  | cons row rest ih =>
    obtain ⟨e,op⟩ := row
    rw [cons] at ok
    obtain ⟨u,step,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨back,flow⟩ := ih more
    exact ⟨fun start => back (Ledger.preserves step start),
      fun a => AssetHistory.append (AssetHistory.single e step) (flow a)⟩

/-- Every cut of the journal, including one inside a committed invocation,
    admits exactly one intermediate principal ledger. The intermediate
    state need not have been externally visible. -/
theorem cut {xs : List (Invocation n)} (split : journal s xs = left ++ right) :
    ∃ u, replay s left = some u ∧ replay u right = some (execute s xs) ∧
      (∀ v, replay s left = some v → v = u) ∧
      (Backed s → Backed u) ∧
      ∀ a, Reconciled a s u left ∧ Reconciled a u (execute s xs) right := by
  have ok := reconstruct s xs
  rw [split,append] at ok
  obtain ⟨u,first,last⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨u,first,last,fun _ h => Option.some.inj (h.symm.trans first),
    (reconciles first).1,fun a => ⟨(reconciles first).2 a,(reconciles last).2 a⟩⟩

open SignedHistory (Call Row log)

/-- Tie the reconstructed state to the original grant at that exact
    instruction. Repeated identical rows keep separate positions. -/
def AdmittedAt (s : State n) (xs : List (Call n)) (before : List (Row n))
    (row : Row n) (after : List (Row n)) : Prop :=
  ∃ x ∈ xs, ∃ u v,
    row.tag = x.tag ∧ row.entry = x.inv.entry ∧ row.op ∈ x.inv.ops ∧
    replay s (before.map Row.drop) = some u ∧
    x.inv.auth u row.op = true ∧ Ledger.allowed u row.op.asset row.op.action = true ∧
    Ledger.step x.inv.auth u row.op = some v ∧
    replay v (after.map Row.drop) = some (execute s (xs.map Call.inv)) ∧
    (Backed s → Backed u ∧ Backed v) ∧
    ∀ i, Ledger.debit i row.op.action ≤ u.balance row.op.asset i ∧
      v.balance row.op.asset i + Ledger.debit i row.op.action =
        u.balance row.op.asset i + Ledger.credit i row.op.action

theorem atPosition {xs : List (Call n)} {before after : List (Row n)} {row : Row n}
    (atRow : log s xs = before ++ row :: after) : AdmittedAt s xs before row after := by
  obtain ⟨prior,x,later,l,r,u,v,final,split,tag,root,ops,earlier,_,pre,grant,step,_⟩ :=
    SignedHistory.occurrence atRow
  have start : replay s (before.map Row.drop) = some u := by
    rw [earlier,List.map_append,append,SignedHistory.forget,reconstruct,List.map_map]
    exact batch x.inv.entry pre
  have ok : Ledger.allowed u row.op.asset row.op.action = true := by
    apply Classical.byContradiction
    intro no
    simp [Ledger.step,no] at step
  have endState := reconstruct s (xs.map Call.inv)
  rw [← SignedHistory.forget,atRow,List.map_append,append,start] at endState
  change replay u ((row.entry,row.op) :: after.map Row.drop) = _ at endState
  rw [cons,admitted step] at endState
  refine ⟨x,by rw [split]; simp,u,v,tag,root,by rw [ops]; simp,start,grant,ok,step,
    endState,?_,(Ledger.exact_step step).2.1⟩
  intro backed
  have h := (reconciles start).1 backed
  exact ⟨h,Ledger.preserves step h⟩

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} (s : State n) (xs : List (Call n)),
    Mapped entries (xs.map Call.inv) →
    let rows := log s xs
    let t := execute s (xs.map Call.inv)
    replay s (rows.map Row.drop) = some t ∧
    (∀ before after, rows = before ++ after →
      ∃ u, replay s (before.map Row.drop) = some u ∧ replay u (after.map Row.drop) = some t ∧
        (∀ v, replay s (before.map Row.drop) = some v → v = u) ∧
        (Backed s → Backed u) ∧
        ∀ a, Reconciled a s u (before.map Row.drop) ∧ Reconciled a u t (after.map Row.drop)) ∧
    ∀ before row after, rows = before ++ row :: after →
      Attributed entries row.entry row.op ∧ AdmittedAt s xs before row after

theorem checked {entries : List Entry} (pass : approved entries) : Checked entries := by
  intro n s xs mapped
  refine ⟨?_,?_,?_⟩
  · rw [SignedHistory.forget]
    exact reconstruct s _
  · intro before after split
    apply cut
    rw [← SignedHistory.forget,split,List.map_append]
  · intro before row after split
    have mem : row ∈ log s xs := by rw [split]; simp
    have hit := List.mem_map_of_mem (f := Row.drop) mem
    rw [SignedHistory.forget] at hit
    exact ⟨(AssetHistory.recorded pass mapped hit).1,atPosition split⟩

end SoraSwap.AssetReplay

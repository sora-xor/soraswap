/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OperationDelta
import SoraSwap.ApprovalSites
import SoraSwap.SharedSeries
import SoraSwap.AssetReplay

/-! Connect the in-call ordinal to the global journal position. Replaying
up to that position determines both intermediate principal ledgers. -/
namespace SoraSwap.PostedLeg
open Ledger (Admit State Op)
open MultiSigner (Step Call ledger invocations)
open AssetAccess (Entry)
open AssetHistory (Journal journal)
open AssetReplay (replay)
open SignerTimeline (Population)
open OperationDelta (Change)

variable {n : Nat} {p : Population} {s t u v : State n} {xs l r : List (Step p n)}
  {x : Call n} {first last : List (Op n)} {op : Op n} {i : Nat} {e : Entry}

def log (s : State n) (xs : List (Step p n)) := journal s (invocations xs)

theorem cut (loc : xs = l ++ .invoke x :: r)
    (leg : x.inv.ops = first ++ op :: last)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) :
    log s xs = (log s l ++ first.map (x.inv.entry, ·)) ++
      (x.inv.entry,op) :: (last.map (x.inv.entry, ·) ++ log t r) := by
  unfold log
  rw [loc,SharedSeries.journal_append]
  change _ ++ journal (ledger s l) (x.inv :: invocations r) = _
  rw [journal,ran]
  simp only [leg,List.map_append,List.map_cons,List.append_assoc,List.cons_append]

private theorem approved {auth : Admit n} (entry : Entry)
    (ok : Ledger.run auth s first = some t) :
    replay s (first.map (entry, ·)) = some t := by
  have h := AssetReplay.reconstruct s [⟨entry,auth,first⟩]
  simpa [journal,AssetTrace.execute,Ledger.commit,ok] using h

structure Frames (s : State n) (xs : List (Step p n)) (i : Nat) (e : Entry) (op : Op n)
    (u v : State n) : Prop where
  row : (log s xs)[i]? = some (e,op)
  before : replay s ((log s xs).take i) = some u
  after : replay s ((log s xs).take (i+1)) = some v
  remaining : replay v ((log s xs).drop (i+1)) = some (ledger s xs)
  backed : Ledger.Backed s → Ledger.Backed u ∧ Ledger.Backed v ∧ Ledger.Backed (ledger s xs)

theorem Frames.unique {f : Entry} {q : Op n} {w z : State n}
    (one : Frames s xs i e op u v) (two : Frames s xs i f q w z) :
    e = f ∧ op = q ∧ u = w ∧ v = z := by
  obtain ⟨name,item⟩ := Prod.mk.inj (Option.some.inj (one.row.symm.trans two.row))
  exact ⟨name,item,Option.some.inj (one.before.symm.trans two.before),
    Option.some.inj (one.after.symm.trans two.after)⟩

theorem frames (loc : xs = l ++ .invoke x :: r)
    (leg : x.inv.ops = first ++ op :: last)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (rank : (log s l).length + first.length = i)
    (ok : OperationDelta.At x.inv.auth (ledger s l) first op last t u v) :
    Frames s xs i x.inv.entry op u v := by
  let prefixRows := log s l ++ first.map (x.inv.entry, ·)
  let tailRows := last.map (x.inv.entry, ·) ++ log t r
  have split : log s xs = prefixRows ++ (x.inv.entry,op) :: tailRows := cut loc leg ran
  have size : prefixRows.length = i := by simpa [prefixRows] using rank
  have left : replay s prefixRows = some u := by
    rw [show prefixRows = journal s (invocations l) ++ first.map (x.inv.entry, ·) from rfl,
      AssetReplay.append,AssetReplay.reconstruct]
    exact approved _ ok.before
  have one : replay u [(x.inv.entry,op)] = some v := by
    apply approved (first := [op]) (auth := x.inv.auth)
    rw [Ledger.run,OperationDelta.step_iff.mp ok.change]
    rfl
  have longer := congrArg (fun ys => replay s ys) (List.take_append_drop (i+1) (log s xs))
  have pre : replay s ((log s xs).take i) = some u := by
    rw [split,← size,List.take_left]; exact left
  have post : replay s ((log s xs).take (i+1)) = some v := by
    have enough : (prefixRows ++ [(x.inv.entry,op)]).length = i+1 := by simp [size]
    rw [split,show prefixRows ++ (x.inv.entry,op) :: tailRows =
      (prefixRows ++ [(x.inv.entry,op)]) ++ tailRows by simp,
      ← enough,List.take_left,AssetReplay.append,left]
    exact one
  have full : replay s (log s xs) = some (ledger s xs) := AssetReplay.reconstruct _ _
  rw [AssetReplay.append,post,full] at longer
  exact ⟨ApprovalSites.index split size,pre,post,longer,fun initial =>
    ⟨(AssetReplay.reconciles pre).1 initial,(AssetReplay.reconciles post).1 initial,
      (AssetReplay.reconciles full).1 initial⟩⟩

end SoraSwap.PostedLeg

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeHistory

/-! Recover the exact transaction and host operation of any birth,
including births found by comparing the endpoint images. -/
namespace SoraSwap.LifeReverse
open StateRoot (Bytes)
open LifeRun (Row)
open LifeClock (Capture Trace)
open LifeCoverage (Verified rows grid)
open LifeColumn (change column)
open SignerTimeline (Population)
open PurposeContract (Data)
open MultiSigner (Call)
open QuantitySource (Entry)
open QuantityFact (monetary)
open EffectAudit (batches)
open SignerAudit (inputs)
open KeyedAssets (Registry)
open Ledger (Op Asset)

variable {n : Nat} {pop : Population} {r : Registry n} {x : Call n} {y : Entry} {tr : Trace}
  {a : Row} {t : Nat} {c : Data pop n} {b : Capture}

theorem arises {o : Op n} {xs : List (Op n)}
    (h : change (r.definition o.asset) y tr xs o = .birth t) : monetary o = false := by
  cases money : monetary o with
  | false => rfl
  | true =>
    simp only [change,money,ite_true] at h
    split at h
    · split at h <;> contradiction
    · contradiction

theorem recover (mem : a ∈ column r x y tr) (action : a.action = .birth t) :
    ∃ left right asset, x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right ∧
      a = ⟨y.index,y.identity,left.length,r.definition asset,.birth t⟩ := by
  obtain ⟨i,lt,h⟩ := List.mem_mapIdx.mp mem
  let o := x.inv.ops[i]
  let left := x.inv.ops.take i
  have act : change (r.definition o.asset) y tr left o = .birth t := by
    rw [← h] at action
    exact action
  have reg := arises act
  have isReg : o = ⟨o.asset,.registerOnce⟩ := by
    generalize o = z at reg ⊢
    cases z with
    | mk asset kind => cases kind <;> first | rfl | contradiction
  have split : x.inv.ops = left ++ o :: x.inv.ops.drop (i+1) :=
    LifeBlock.slice (List.getElem?_eq_getElem lt)
  refine ⟨left,x.inv.ops.drop (i+1),o.asset,split.trans (by rw [← isReg]),?_⟩
  have size : left.length = i := by simp [left,Nat.min_eq_left (Nat.le_of_lt lt)]
  rw [← h,size]
  change Row.mk _ _ _ _ (change (r.definition o.asset) y tr left o) = _
  rw [act]

theorem birth (pass : Verified c b) (mem : a ∈ rows c b) (action : a.action = .birth t) :
    ∃ (i : Nat) (x : Call n) (y : Entry) (tr : Trace) (left right : List (Op n)) (asset : Asset),
      (batches c.s (inputs c.xs))[i]? = some x ∧ c.e.source[i]? = some y ∧
      b.traces[i]? = some tr ∧
      x.inv.ops = left ++ ⟨asset,.registerOnce⟩ :: right ∧
      a = ⟨y.index,y.identity,left.length,c.r.keys.definition asset,.birth t⟩ ∧
      tr.seeds[t]? = some ⟨t,some ⟨left.length,c.r.keys.definition asset⟩⟩ := by
  obtain ⟨col,tx,item⟩ := List.mem_flatten.mp mem
  obtain ⟨i,atTx⟩ := List.getElem?_of_mem tx
  obtain ⟨x,y,tr,call,source,capture,clock,eq⟩ := LifeBlock.recovered pass.clock atTx
  subst col
  obtain ⟨left,right,asset,ops,pair⟩ := recover item action
  have ok := clock.clock
  rw [ops] at ok
  obtain ⟨time,seed,tick,_⟩ := LifeClock.located ok rfl
  have hit := LifeColumn.atHost c.r.keys y tr ops
  have placed := LifeBlock.placed (show (grid c b)[i]? = some _ from atTx) hit
  obtain ⟨tail,whereAt⟩ := placed
  have act : change (c.r.keys.definition asset) y tr left ⟨asset,.registerOnce⟩ = .birth time := by
    simp [change,monetary,seed]
  rw [act] at whereAt
  have unique := (LifeCoverage.installed pass whereAt rfl).2.2.2.2
  have existsBirth : (a,t) ∈ LifeOnce.births a.key (rows c b) := by
    apply List.mem_filterMap.mpr
    exact ⟨a,mem,by simp [action]⟩
  rw [pair] at existsBirth
  simp only [unique,List.mem_singleton,Prod.mk.injEq] at existsBirth
  exact ⟨i,x,y,tr,left,right,asset,call,source,capture,ops,pair,by rw [existsBirth.2]; exact tick⟩

end SoraSwap.LifeReverse

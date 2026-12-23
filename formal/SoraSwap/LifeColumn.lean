/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeRun

/-! Join three orders within the same successful call. The host index
counts every operation. Only payments advance the D7 index. Registrations
select their actual shared clock positions from the seed capture. -/
namespace SoraSwap.LifeColumn
open StateRoot (Word Bytes)
open LifeClock (Trace selected matchesCall)
open LifeRun (Row Change)
open QuantitySource (Entry)
open QuantityFact (Fact monetary)
open QuantityTape (count registrations)
open KeyedAssets (Registry)
open Ledger (Op)
open MultiSigner (Call)
open PurposePlan (Policy Rules lookup)

variable {n : Nat}

def change (key : Bytes) (y : Entry) (tr : Trace) (prior : List (Op n)) (o : Op n) : Change :=
  if monetary o then
    let j := count prior
    match y.effects[j]? with
    | some raw =>
      if raw.definition = key ∧ raw.ordinal = j then .payment j raw.incarnation else .missing
    | none => .missing
  else
    match (selected tr.seeds)[registrations prior]? with
    | some (time,_) => .birth time
    | none => .missing

def column (r : Registry n) (x : Call n) (y : Entry) (tr : Trace) :=
  x.inv.ops.mapIdx fun host o =>
    let key := r.definition o.asset
    Row.mk y.index y.identity host key (change key y tr (x.inv.ops.take host) o)

def plan (header : Word) (tr : Trace) (p : Policy) :=
  decide (p.ordinals = (selected tr.seeds).map Prod.fst ∧
    (p.ordinals ≠ [] → p.header = some header))

def aligned (r : Registry n) (rules : Rules) (header : Word)
    (x : Call n) (y : Entry) (tr : Trace) :=
  matchesCall r x.inv.ops y.identity tr &&
    (lookup rules x).any (plan header tr) &&
    decide (count x.inv.ops = y.effects.length)

structure Checked (r : Registry n) (rules : Rules) (header : Word)
    (x : Call n) (y : Entry) (tr : Trace) : Prop where
  clock : matchesCall r x.inv.ops y.identity tr = true
  policy : ∃ p, lookup rules x = some p ∧ plan header tr p = true
  total : count x.inv.ops = y.effects.length

variable {r : Registry n} {rules : Rules} {header : Word} {tr : Trace} {x : Call n}
  {y : Entry} {left right : List (Op n)} {o : Op n} {raw : Fact Bytes} {p : Policy}

theorem checked (ok : aligned r rules header x y tr = true) : Checked r rules header x y tr := by
  simp only [aligned,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem atHost (r : Registry n) (y : Entry) (tr : Trace)
    (ops : x.inv.ops = left ++ o :: right) :
    (column r x y tr)[left.length]? = some ⟨y.index,y.identity,left.length,r.definition o.asset,
      change (r.definition o.asset) y tr left o⟩ := by
  rw [column,List.getElem?_mapIdx,ops,List.getElem?_append_right (by omega),
    Nat.sub_self,List.take_left]
  rfl

theorem payment (r : Registry n) (tr : Trace) (ops : x.inv.ops = left ++ o :: right)
    (money : monetary o = true) (effect : y.effects[count left]? = some raw)
    (key : raw.definition = r.definition o.asset) (idx : raw.ordinal = count left) :
    (column r x y tr)[left.length]? =
      some ⟨y.index,y.identity,left.length,r.definition o.asset,.payment (count left) raw.incarnation⟩ := by
  rw [atHost r y tr ops]
  simp only [change,money,ite_true,effect,key,idx,and_self]

theorem registration (ok : Checked r rules header x y tr)
    (ops : x.inv.ops = left ++ o :: right) (reg : monetary o = false)
    (signed : lookup rules x = some p) :
    ∃ time, p.header = some header ∧ p.ordinals[registrations left]? = some time ∧
      tr.seeds[time]? = some ⟨time,some ⟨left.length,r.definition o.asset⟩⟩ ∧ time+1 < 256^8 ∧
      (column r x y tr)[left.length]? =
        some ⟨y.index,y.identity,left.length,r.definition o.asset,.birth time⟩ := by
  obtain ⟨clock,⟨policy,hit,approved⟩,_⟩ := ok
  cases Option.some.inj (hit.symm.trans signed)
  rw [ops] at clock
  obtain ⟨time,atSeed,actual,bound⟩ := LifeClock.located clock reg
  simp only [plan,decide_eq_true_eq] at approved
  have found : p.ordinals[registrations left]? = some time := by
    rw [approved.1,List.getElem?_map,atSeed]; rfl
  have ne : p.ordinals ≠ [] := by intro eq; simp [eq] at found
  refine ⟨time,approved.2 ne,found,actual,bound,?_⟩
  rw [atHost r y tr ops]
  simp [change,reg,atSeed]

end SoraSwap.LifeColumn

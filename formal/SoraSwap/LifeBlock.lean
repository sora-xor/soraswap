/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeColumn

/-! There is exactly one clock per accepted call and per original
execution entry, including entries that emit no quantity statement. -/
namespace SoraSwap.LifeBlock
open StateRoot (Bytes)
open LifeClock (Trace Capture)
open LifeRun (Row)
open LifeColumn (aligned column Checked)
open QuantitySource (Entry)
open KeyedAssets (Registry)
open MultiSigner (Call)
open PurposePlan (Rules)

variable {n : Nat}

structure Packet (n : Nat) where
  call : Call n
  entry : Entry
  trace : Trace

def packets (xs : List (Call n)) (ys : List Entry) (b : Capture) :=
  (xs.zipWith Prod.mk ys).zipWith (fun pair tr => Packet.mk pair.1 pair.2 tr) b.traces

def columns (r : Registry n) (xs : List (Call n)) (ys : List Entry) (b : Capture) :=
  (packets xs ys b).map fun z => column r z.call z.entry z.trace

def check (r : Registry n) (rules : Rules) (xs : List (Call n)) (ys : List Entry) (b : Capture) :=
  decide (xs.length = ys.length ∧ ys.length = b.traces.length) &&
    (packets xs ys b).all fun z => aligned r rules b.header z.call z.entry z.trace

variable {xs : List (Call n)} {ys : List Entry} {b : Capture} {r : Registry n} {rules : Rules}
  {i j : Nat} {x : Call n} {y : Entry} {tr : Trace} {rows : List Row} {row : Row}

theorem slice {α : Type} {ls : List α} {x : α} (hit : ls[i]? = some x) :
    ls = ls.take i ++ x :: ls.drop (i+1) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have h := List.take_append_drop i ls
  rw [List.drop_eq_getElem_cons lt,eq] at h
  exact h.symm

theorem index (a : xs[i]? = some x) (e : ys[i]? = some y) (c : b.traces[i]? = some tr) :
    (packets xs ys b)[i]? = some ⟨x,y,tr⟩ := by
  simp [packets,List.getElem?_zipWith,a,e,c]

theorem packet (ok : check r rules xs ys b = true) (a : xs[i]? = some x)
    (e : ys[i]? = some y) (c : b.traces[i]? = some tr) :
    Checked r rules b.header x y tr ∧ (columns r xs ys b)[i]? = some (column r x y tr) := by
  have hit := index a e c
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨LifeColumn.checked (ok.2 _ (List.mem_of_getElem? hit)),
    by rw [columns,List.getElem?_map,hit]; rfl⟩

theorem selected (ok : check r rules xs ys b = true) (a : xs[i]? = some x)
    (e : ys[i]? = some y) :
    ∃ tr, b.traces[i]? = some tr ∧ Checked r rules b.header x y tr ∧
      (columns r xs ys b)[i]? = some (column r x y tr) := by
  have size := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
  have valid : i < b.traces.length := size ▸ (List.getElem?_eq_some_iff.mp e).choose
  exact ⟨_,List.getElem?_eq_getElem valid,packet ok a e (List.getElem?_eq_getElem valid)⟩

theorem captured (ok : check r rules xs ys b = true) (seen : b.traces[i]? = some tr) :
    ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧ Checked r rules b.header x y tr ∧
      (columns r xs ys b)[i]? = some (column r x y tr) := by
  have size := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have valid : i < b.traces.length := (List.getElem?_eq_some_iff.mp seen).choose
  have a := List.getElem?_eq_getElem (show i < xs.length by rw [size.1,size.2]; exact valid)
  have e := List.getElem?_eq_getElem (show i < ys.length by rw [size.2]; exact valid)
  exact ⟨_,_,a,e,packet ok a e seen⟩

theorem recovered (ok : check r rules xs ys b = true) (seen : (columns r xs ys b)[i]? = some rows) :
    ∃ x y tr, xs[i]? = some x ∧ ys[i]? = some y ∧ b.traces[i]? = some tr ∧
      Checked r rules b.header x y tr ∧ rows = column r x y tr := by
  have valid := (List.getElem?_eq_some_iff.mp seen).choose
  simp only [columns,List.length_map,packets,List.length_zipWith] at valid
  have atTrace := List.getElem?_eq_getElem (show i < b.traces.length by omega)
  obtain ⟨x,y,a,e,good,eq⟩ := captured ok atTrace
  exact ⟨x,y,_,a,e,atTrace,good,Option.some.inj (seen.symm.trans eq)⟩

def before (cs : List (List Row)) (i j : Nat) :=
  (cs.take i).flatten ++ ((cs[i]?).getD []).take j

theorem placed {cs : List (List Row)} (tx : cs[i]? = some rows) (op : rows[j]? = some row) :
    ∃ later, cs.flatten = before cs i j ++ row :: later := by
  refine ⟨rows.drop (j+1) ++ (cs.drop (i+1)).flatten,?_⟩
  calc
    cs.flatten = (cs.take i).flatten ++ rows ++ (cs.drop (i+1)).flatten := by
      exact (congrArg List.flatten (slice tx)).trans (by simp)
    _ = _ := by
      unfold before
      rw [tx,Option.getD_some]
      simp only [List.append_assoc]
      rw [← List.cons_append,← List.append_assoc _ (_ :: _),← slice op]

end SoraSwap.LifeBlock

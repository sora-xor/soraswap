/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetEmission

/-! Compare the entire event projection by replaying each operation. Each
group uses consecutive original positions. Non-asset events may separate
groups. No tail may remain when the journal ends. -/
namespace SoraSwap.EventJournal
open EventProjection (Item Indexed)
open AssetEmission (Rules Presence presence next group eligible)
open StateRoot (Bytes)
open KeyedAssets (Checkpoint)
open AssetHistory (Journal)
open Ledger (State Op step)

variable {n : Nat}

def atPositions (first : Nat) : List (Item Nat) → List Indexed
  | [] => []
  | x :: xs => ⟨first,x⟩ :: atPositions (first+1) xs

def block (events : List Indexed) (items : List (Item Nat)) :=
  decide (events.take items.length = atPositions ((events.head?.map Indexed.position).getD 0) items)

def run (r : Rules n) (b : Checkpoint) (s : State n) (p : Presence) :
    Journal n → List Indexed → Option Presence
  | [],rows => if rows.isEmpty then some p else none
  | (_,o) :: tail,rows => do
    guard (eligible r b o)
    let t ← step (fun _ _ => true) s o
    let items := group r p s t o
    guard (block rows items)
    run r b t (next r p t o) tail (rows.drop items.length)

def check (r : Rules n) (b : Checkpoint) (s : State n) (js : Journal n) (rows : List Indexed) :=
  match run r b s (presence b.initial) js rows with
  | none => false
  | some last =>
    (KeyedAssets.balanceKeys r.keys js).all fun k => decide (last k = presence b.final k)

inductive Realized (r : Rules n) (b : Checkpoint) :
    State n → Presence → Journal n → List Indexed → State n → Presence → Prop where
  | nil (s : State n) (p : Presence) : Realized r b s p [] [] s p
  | cons {s t z : State n} {p last : Presence} {e : AssetAccess.Entry} {o : Op n}
      {js : Journal n} {rows : List Indexed} (i : Nat)
      (approved : eligible r b o = true)
      (paid : step (fun _ _ => true) s o = some t)
      (tail : Realized r b t (next r p t o) js rows z last) :
      Realized r b s p ((e,o) :: js) (atPositions i (group r p s t o) ++ rows) z last

variable {r : Rules n} {b : Checkpoint} {s t z : State n} {p last : Presence}
  {js left right : Journal n} {rows : List Indexed} {k : Bytes}

theorem items (i : Nat) (xs : List (Item Nat)) :
    (atPositions i xs).map Indexed.item = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [atPositions,ih]

theorem indexed (i : Nat) (xs : List (Item Nat)) :
    (atPositions i xs).map Indexed.position = List.range' i xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [atPositions,ih,List.range']

theorem replay (pass : run r b s p js rows = some last) :
    ∃ t, AssetReplay.replay s js = some t ∧ Realized r b s p js rows t last := by
  induction js generalizing s p rows with
  | nil =>
    cases rows <;> simp [run] at pass
    subst last
    exact ⟨s,rfl,.nil _ _⟩
  | cons hd tail ih =>
    obtain ⟨e,o⟩ := hd
    simp only [run,bind,Option.bind_eq_some_iff] at pass
    obtain ⟨_,grant,u,paid,_,observed,more⟩ := pass
    obtain ⟨finish,history,real⟩ := ih more
    refine ⟨finish,by rw [AssetReplay.cons,paid]; exact history,?_⟩
    have ok : eligible r b o = true := by simpa [guard] using grant
    have matched : block rows (group r p s u o) = true := by simpa [guard] using observed
    have recd := Realized.cons (e := e) ((rows.head?.map Indexed.position).getD 0) ok paid real
    rw [← of_decide_eq_true matched,List.take_append_drop] at recd
    exact recd

theorem outside (real : Realized r b s p js rows t last)
    (other : k ∉ KeyedAssets.balanceKeys r.keys js) : last k = p k := by
  induction real with
  | nil => rfl
  | @cons _ _ _ _ _ e o tail _ i grant paid more ih =>
    have split : k ∉ KeyedAssets.balanceKeys r.keys [(e,o)] ∧
        k ∉ KeyedAssets.balanceKeys r.keys tail := by
      simpa [KeyedAssets.balanceKeys] using other
    exact (ih split.2).trans (AssetEmission.unaffected split.1)

theorem checked {u v : KeyedWorld.World}
    (tables : KeyedAssets.Verified r.keys b s t js u v)
    (closing : AssetReplay.replay s js = some t)
    (ok : check r b s js rows = true) :
    Realized r b s (presence b.initial) js rows t (presence b.final) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i last passed
  obtain ⟨_,result,real⟩ := replay passed
  cases Option.some.inj (closing.symm.trans result)
  have equal : last = presence b.final := by
    funext key
    by_cases hit : key ∈ KeyedAssets.balanceKeys r.keys js
    · exact of_decide_eq_true (List.all_eq_true.mp ok key hit)
    · rw [outside real hit,presence,presence,tables.otherBalances key hit]
  exact equal ▸ real

/-- Locate the exact consecutive group of any occurrence, even if an
identical transfer also appears elsewhere in this journal. -/
theorem split {e : AssetAccess.Entry} {o : Op n}
    (real : Realized r b s p (left ++ (e,o) :: right) rows z last) :
    ∃ before after a m t i, rows = before ++ atPositions i (group r m a t o) ++ after ∧
      Realized r b s p left before a m ∧ eligible r b o = true ∧
      step (fun _ _ => true) a o = some t ∧ Realized r b t (next r m t o) right after z last := by
  induction left generalizing s p rows with
  | nil =>
    cases real with
    | cons i ok paid tail => exact ⟨[],_,_,_,_,i,rfl,.nil _ _,ok,paid,tail⟩
  | cons hd rest ih =>
    obtain ⟨name,op⟩ := hd
    cases real with
    | cons j first pay tail =>
      obtain ⟨before,after,a,m,t,i,parts,initial,ok,paid,final⟩ := ih tail
      exact ⟨_ ++ before,after,a,m,t,i,by simp [parts,List.append_assoc],
        .cons j first pay initial,ok,paid,final⟩

end SoraSwap.EventJournal

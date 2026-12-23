/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOrigin

/-!
Compute intra-contract writer reachability from the direct calls of the
checked operand projection. Exhausting the recursion budget fails. A
successful computation covers paths of arbitrary length in this graph.
-/
namespace SoraSwap.CodeLocal
open AssetBinding (get)
open AssetBindings (all owners)

def children (owner name : String) :=
  match get all name with
  | none => []
  | some f => (f.calls.map AssetBinding.Call.target).filter fun k =>
      decide ((k,owner) ∈ owners)

inductive Calls (owner : String) : String → String → Prop
  | here (name) : Calls owner name name
  | via {name next target} : next ∈ children owner name →
      Calls owner next target → Calls owner name target

def union (f : String → Option (List String)) : List String → Option (List String)
  | [] => some []
  | n :: ns => do
    let a ← f n
    let b ← union f ns
    return a ++ b

def collect (owner : String) : Nat → String → Option (List String)
  | 0, _ => none
  | depth+1, name => do
    let below ← union (collect owner depth) (children owner name)
    return name :: below

variable {names found : List String} {f : String → Option (List String)}
  {target owner name : String} {depth : Nat}

theorem joined (ok : union f names = some found) :
    target ∈ found ↔ ∃ n ∈ names, ∃ xs, f n = some xs ∧ target ∈ xs := by
  induction names generalizing found with
  | nil => simp [union] at ok; simp [ok]
  | cons n ns ih =>
    simp only [union,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨a,first,b,rest,rfl⟩ := ok
    rw [List.mem_append,ih rest]
    simp [first]

theorem present {n : String} (ok : union f names = some found) (mem : n ∈ names) :
    ∃ ys, f n = some ys := by
  induction names generalizing found with
  | nil => contradiction
  | cons k ns ih =>
    simp only [union,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,head,_,next,_⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,head⟩
    · exact ih next later

theorem collected (ok : collect owner depth name = some found) :
    target ∈ found ↔ Calls owner name target := by
  induction depth generalizing name found with
  | zero => contradiction
  | succ d ih =>
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨xs,h,rfl⟩ := ok
    rw [List.mem_cons,joined h]
    constructor
    · rintro (rfl | ⟨n,edge,ys,atN,mem⟩)
      · exact .here _
      · exact .via edge ((ih atN).mp mem)
    · intro route
      cases route with
      | here => exact .inl rfl
      | @via a b c edge tail =>
        obtain ⟨ys,atN⟩ := present h edge
        exact .inr ⟨b,edge,ys,atN,(ih atN).mpr tail⟩

end SoraSwap.CodeLocal

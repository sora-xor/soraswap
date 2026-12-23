/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeContract

/-! The lifecycle counter belongs to one transaction. A pending contract
transition also consumes a position. The execution header is captured
when the registration runs, separately from the certified final header. -/
namespace SoraSwap.LifeClock
open StateRoot (Bytes Word)
open QuantitySource (Entry)
open KeyedAssets (Registry)
open Ledger (Op)
open QuantityFact (monetary)
open QuantityTape (registrations)

structure Site where
  host : Nat
  key : Bytes
  deriving DecidableEq

structure Seed where
  ordinal : Nat
  registration : Option Site
  deriving DecidableEq

structure Trace where
  identity : Bytes
  seeds : List Seed
  deriving DecidableEq

structure Capture where
  header : Word
  traces : List Trace
  deriving DecidableEq

def marked (hash : Bytes) := decide (hash.length = 32 ∧ (hash.getD 31 0 &&& 1) = 1)

def order (ss : List Seed) :=
  decide (ss.length < 256^8 ∧ ss.map Seed.ordinal = List.range ss.length)

def selected (ss : List Seed) := ss.filterMap fun s => s.registration.map (s.ordinal,·)

variable {n : Nat}

def sites (r : Registry n) (ops : List (Op n)) :=
  (ops.mapIdx fun i o =>
    if monetary o then none else some (Site.mk i (r.definition o.asset))).filterMap id

def matchesCall (r : Registry n) (ops : List (Op n)) (identity : Bytes) (tr : Trace) :=
  (marked identity && order tr.seeds) &&
    decide (tr.identity = identity ∧ (selected tr.seeds).map Prod.snd = sites r ops)

variable {tr : Trace} {ss : List Seed} {j : Nat} {s : Seed} {r : Registry n}
  {left right : List (Op n)} {o : Op n} {identity : Bytes}

theorem identityHash {ops : List (Op n)} (ok : matchesCall r ops identity tr = true) :
    tr.identity = identity ∧ tr.identity.length = 32 ∧ (tr.identity.getD 31 0 &&& 1) = 1 := by
  simp only [matchesCall,Bool.and_eq_true,marked,decide_eq_true_eq] at ok
  rw [ok.2.1]
  exact ⟨rfl,ok.1.1⟩

theorem numbered (ok : order ss = true) (atSeed : ss[j]? = some s) :
    s.ordinal = j ∧ j + 1 < 256^8 := by
  simp only [order,decide_eq_true_eq] at ok
  have lt := List.getElem?_eq_some_iff.mp atSeed
  have eq := congrArg (fun xs : List Nat => xs[j]?) ok.2
  rw [List.getElem?_map,atSeed,List.getElem?_range lt.choose] at eq
  exact ⟨Option.some.inj eq,Nat.lt_of_le_of_lt lt.choose ok.1⟩

theorem tick (ok : order ss = true) {time : Nat} {place : Site}
    (mem : (time,place) ∈ selected ss) :
    ss[time]? = some ⟨time,some place⟩ ∧ time+1 < 256^8 := by
  obtain ⟨⟨i,s⟩,inList,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨k,slot⟩ := List.getElem?_of_mem inList
  obtain ⟨idx,lt⟩ := numbered ok slot
  cases s <;> simp at h
  obtain ⟨rfl,rfl⟩ := h
  change i = _ at idx
  subst i
  exact ⟨slot,lt⟩

theorem size (r : Registry n) (ops : List (Op n)) :
    (sites r ops).length = registrations ops := by
  suffices ∀ d : Nat, ((ops.mapIdx fun i o =>
      if monetary o then none else some (Site.mk (i+d) (r.definition o.asset))).filterMap id).length =
        registrations ops by
    exact this 0
  induction ops with
  | nil => intro d; rfl
  | cons x xs ih =>
    intro d
    cases money : monetary x <;>
      simp [List.mapIdx_cons,money,registrations,Nat.add_assoc,Nat.add_comm 1] at *
    · exact ih (d+1)
    · exact ih (d+1)

theorem slot (r : Registry n) (left right : List (Op n)) (o : Op n)
    (reg : monetary o = false) :
    (sites r (left ++ o :: right))[registrations left]? =
      some ⟨left.length,r.definition o.asset⟩ := by
  rw [← size r left]
  unfold sites
  rw [List.mapIdx_append,List.filterMap_append,List.getElem?_append_right (by omega),
    Nat.sub_self,List.mapIdx_cons]
  simp [reg]

theorem located (ok : matchesCall r (left ++ o :: right) identity tr = true)
    (reg : monetary o = false) :
    ∃ time, (selected tr.seeds)[registrations left]? =
        some (time,⟨left.length,r.definition o.asset⟩) ∧
      tr.seeds[time]? = some ⟨time,some ⟨left.length,r.definition o.asset⟩⟩ ∧ time+1 < 256^8 := by
  simp only [matchesCall,Bool.and_eq_true,decide_eq_true_eq] at ok
  have get := slot r left right o reg
  rw [← ok.2.2,List.getElem?_map] at get
  obtain ⟨⟨ordinal,loc⟩,row,same⟩ := Option.map_eq_some_iff.mp get
  change loc = _ at same
  subst loc
  exact ⟨ordinal,row,tick ok.1.2 (List.mem_of_getElem? row)⟩

end SoraSwap.LifeClock

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueSponsor

/-! Optional spend-lease map supplied with a program quote. The ordinary
validated quote has no selections. For a supplied map the key order is
asset-definition order, and multiple assets may select one lease. -/
namespace SoraSwap.QueueLease

open SigningFiles (Bytes)
open QueueRows (Resource keys make cost total)
open QueueStore (Quote Store Valid reserve)
open QueueSponsor (direct charge)
open FeeLimits (Bill)
open FeeDraft (components)

structure Selection where
  asset : Bytes
  id : Bytes
  remaining : Nat

def amounts (b : Bill) (xs : List Selection) (id : Bytes) :=
  (xs.filter fun x => x.id == id).map fun x => charge b x.asset

def consistentLimit (xs : List Selection) (x : Selection) :=
  xs.all fun y => y.id != x.id || y.remaining == x.remaining

def valid (b : Bill) (xs : List Selection) :=
  xs.all fun x =>
    (components b).any (fun y => y.asset == x.asset) &&
    consistentLimit xs x && (QueueDecimal.scan 0 (amounts b xs x.id)).isSome

def Consistent (b : Bill) (xs : List Selection) :=
  ∀ x ∈ xs, (∃ y ∈ components b, y.asset = x.asset) ∧
    (∀ y ∈ xs, y.id = x.id → y.remaining = x.remaining) ∧
    QueueDecimal.Prefixes 0 (amounts b xs x.id)

def append (base : Quote) (b : Bill) (xs : List Selection) : Quote :=
  ⟨base.charges ++ make (xs.map fun x => Resource.lease x.id)
    (fun | .lease id => (amounts b xs id).sum | _ => 0),
    fun
      | .lease id => ((xs.find? fun x => x.id == id).map Selection.remaining).getD 0
      | k => base.limit k⟩

def prepare (base : Quote) (b : Bill) (xs : List Selection) :=
  if valid b xs then some (append base b xs) else none

variable {b : Bill} {xs : List Selection} {x : Selection} {base q : Quote}

theorem agreement : valid b xs = true ↔ Consistent b xs := by
  simp [valid,consistentLimit,Consistent,List.all_eq_true,List.any_eq_true,
    Option.isSome_iff_exists,QueueDecimal.exact QueueDecimal.zero]
  grind

theorem checked : prepare base b xs = some q ↔
    Consistent b xs ∧ append base b xs = q := by
  simp [prepare,agreement]

theorem available (ok : Consistent b xs) (mem : x ∈ xs) :
    (append base b xs).limit (.lease x.id) = x.remaining := by
  have hit : (xs.find? fun y => y.id == x.id).isSome := by
    simp [List.find?_isSome]; exact ⟨x,mem,rfl⟩
  obtain ⟨y,result⟩ := Option.isSome_iff_exists.mp hit
  have same := List.find?_some result
  simp at same
  have retained := (ok x mem).2.1 y (List.mem_of_find?_eq_some result) same
  simp [append,result,retained]

theorem original {k : Resource} (mem : k ∈ keys base.charges) (other : ∀ id, k ≠ .lease id) :
    k ∈ keys (append base b xs).charges ∧
    cost (append base b xs).charges k = cost base.charges k ∧
    (append base b xs).limit k = base.limit k := by
  have present : (base.charges.lookup k).isSome := by
    cases eq : base.charges.lookup k with
    | some => rfl
    | none =>
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
      have ne := List.lookup_eq_none_iff.mp eq p m
      simp at ne
  obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp present
  refine ⟨by simp [append,keys,show k ∈ base.charges.map Prod.fst from mem],?_,?_⟩
  · simp [append,cost,List.lookup_append,eq]
  · cases k <;> first | rfl | exact (other _ rfl).elim

theorem lease {t : SponsorCapacity.Terms} {req : SponsorPolicy.Request}
    {m : SponsorCapacity.Book} (mem : x ∈ xs) :
    let combined := append (direct t req m b) b xs
    .lease x.id ∈ keys combined.charges ∧
    cost combined.charges (.lease x.id) = (amounts b xs x.id).sum := by
  have away : Resource.lease x.id ∉ keys (direct t req m b).charges := by
    intro used
    obtain ⟨_,_,_,_,h⟩ := QueueSponsor.only used
    grind
  have absent : (direct t req m b).charges.lookup (.lease x.id) = none := by
    rw [List.lookup_eq_none_iff]
    intro p inside
    exact bne_iff_ne.mpr (fun eq => away (List.mem_map.mpr ⟨p,inside,eq.symm⟩))
  have here : Resource.lease x.id ∈ xs.map (fun y => Resource.lease y.id) :=
    List.mem_map.mpr ⟨x,mem,rfl⟩
  dsimp only [append]
  constructor
  · rw [keys,List.map_append,List.mem_append]
    exact .inr (QueueRows.contains _ _ |>.mpr here)
  · unfold cost
    rw [List.lookup_append,absent]
    simp only [Option.none_or]
    rw [← cost,QueueRows.read,ite_eq_left here]

theorem bounded {t : SponsorCapacity.Terms} {req : SponsorPolicy.Request}
    {m : SponsorCapacity.Book} {s u : Store} {i : Nat}
    (ready : prepare (direct t req m b) b xs = some q)
    (start : Valid s) (held : reserve s i q = some u) (mem : x ∈ xs) :
    total u.live (.lease x.id) = total s.live (.lease x.id) + (amounts b xs x.id).sum ∧
    total u.live (.lease x.id) ≤ x.remaining := by
  obtain ⟨ok,rfl⟩ := checked.mp ready
  obtain ⟨key,amount⟩ := lease (t := t) (req := req) (m := m) (b := b) mem
  have bound := (QueueStore.bounded start held key).2
  rw [available ok mem] at bound
  exact ⟨by rw [(QueueStore.accounted start held _).1,amount],bound⟩

end SoraSwap.QueueLease

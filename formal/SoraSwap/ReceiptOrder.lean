/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionInput

/-! Ordered delivery selection in the private receipt reader. Verification
is a parameter on the actual record and detached delivery at each position.
The seen list models membership by exact payload bytes, independently of
the signature. Gaps between selected Network indices are allowed. -/
namespace SoraSwap.ReceiptOrder
open StateRoot (Bytes)
open EmissionInput (Delivery)

variable {α : Type}

def after : Option Nat → Nat → Bool
  | none,_ => true
  | some i,j => decide (i < j)

def scan (verify : α → Delivery → Option Nat) (seen : List Bytes) (prev : Option Nat) :
    List α → List Delivery → Option (List Nat)
  | [],[] => some []
  | r :: rs,d :: ds => do
    let j ← verify r d
    if j < 2^32 ∧ after prev j = true ∧ d.payload ∉ seen then
      (scan verify (d.payload :: seen) (some j) rs ds).map (j :: ·)
    else none
  | _,_ => none

def ordered (verify : α → Delivery → Option Nat) (records : List α) (expected : List Delivery) :
    Option (List Nat) :=
  if records.length = expected.length then scan verify [] none records expected else none

structure Valid (verify : α → Delivery → Option Nat) (seen : List Bytes) (prev : Option Nat)
    (records : List α) (expected : List Delivery) (indices : List Nat) : Prop where
  recordsLength : records.length = expected.length
  indicesLength : indices.length = expected.length
  distinct : (expected.map Delivery.payload).Nodup
  increasing : indices.Pairwise (· < ·)
  verified : ∀ (i : Nat) (r : α) (d : Delivery) (j : Nat),
    records[i]? = some r → expected[i]? = some d → indices[i]? = some j →
    verify r d = some j ∧ j < 2^32
  fresh : ∀ value ∈ expected.map Delivery.payload, value ∉ seen
  later : ∀ j ∈ indices, after prev j = true

variable {verify : α → Delivery → Option Nat} {records : List α} {expected : List Delivery}
  {indices : List Nat} {seen : List Bytes} {prev : Option Nat} {r : α} {d : Delivery} {i j : Nat}

theorem unpack :
    Valid verify seen prev (r :: records) (d :: expected) (j :: indices) ↔
    verify r d = some j ∧ j < 2^32 ∧ after prev j = true ∧ d.payload ∉ seen ∧
      Valid verify (d.payload :: seen) (some j) records expected indices := by
  constructor
  · intro h
    obtain ⟨verified,width⟩ := h.verified 0 r d j rfl rfl rfl
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp h.distinct
    obtain ⟨larger,ordered⟩ := List.pairwise_cons.mp h.increasing
    refine ⟨verified,width,h.later _ List.mem_cons_self,h.fresh _ List.mem_cons_self,
      Nat.succ.inj h.recordsLength,Nat.succ.inj h.indicesLength,unique,ordered,
      fun k => h.verified (k+1),?_,fun k hit => decide_eq_true (larger k hit)⟩
    intro value mem old
    rcases List.mem_cons.mp old with eq | prior
    · exact absent (eq ▸ mem)
    · exact h.fresh _ (List.mem_cons_of_mem _ mem) prior
  · rintro ⟨verified,width,advanced,new,tail⟩
    refine ⟨congrArg Nat.succ tail.recordsLength,congrArg Nat.succ tail.indicesLength,
      List.nodup_cons.mpr ⟨fun hit => tail.fresh _ hit List.mem_cons_self,tail.distinct⟩,
      List.pairwise_cons.mpr ⟨fun k hit => of_decide_eq_true (tail.later k hit),tail.increasing⟩,
      ?_,?_,?_⟩
    · intro k x y z hr hd hj
      cases k with
      | zero =>
        cases Option.some.inj hr
        cases Option.some.inj hd
        cases Option.some.inj hj
        exact ⟨verified,width⟩
      | succ k => exact tail.verified k x y z hr hd hj
    · intro value mem
      rcases List.mem_cons.mp mem with eq | hit
      · rw [eq]; exact new
      · exact fun old => tail.fresh _ hit (List.mem_cons_of_mem _ old)
    · intro k mem
      rcases List.mem_cons.mp mem with eq | hit
      · rw [eq]; exact advanced
      · have lt : j < k := of_decide_eq_true (tail.later k hit)
        cases prev with
        | none => rfl
        | some v => exact decide_eq_true (Nat.lt_trans (of_decide_eq_true advanced) lt)

theorem head :
    scan verify seen prev (r :: records) (d :: expected) = some indices ↔
    ∃ j js, indices = j :: js ∧ verify r d = some j ∧ j < 2^32 ∧
      after prev j = true ∧ d.payload ∉ seen ∧
      scan verify (d.payload :: seen) (some j) records expected = some js := by
  rw [scan,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j,found,step⟩
    split at step
    · rename_i ok
      obtain ⟨js,rest,eq⟩ := Option.map_eq_some_iff.mp step
      exact ⟨j,js,eq.symm,found,ok.1,ok.2.1,ok.2.2,rest⟩
    · contradiction
  · rintro ⟨j,js,rfl,found,width,larger,new,rest⟩
    refine ⟨j,found,?_⟩
    rw [ite_eq_left ⟨width,larger,new⟩,rest]
    rfl

theorem invariant :
    scan verify seen prev records expected = some indices ↔
      Valid verify seen prev records expected indices := by
  induction records generalizing expected indices seen prev with
  | nil =>
    cases expected with
    | nil =>
      constructor
      · intro ok
        cases Option.some.inj ok
        exact ⟨rfl,rfl,.nil,.nil,by simp,by simp,by simp⟩
      · intro h
        have empty := List.eq_nil_of_length_eq_zero h.indicesLength
        rw [empty]; rfl
    | cons =>
      exact ⟨by intro h; contradiction,fun h => by cases h.recordsLength⟩
  | cons r records ih =>
    cases expected with
    | nil => exact ⟨by intro h; contradiction,fun h => by cases h.recordsLength⟩
    | cons d expected =>
      rw [head]
      constructor
      · rintro ⟨j,js,rfl,found,width,larger,new,rest⟩
        exact unpack.mpr ⟨found,width,larger,new,ih.mp rest⟩
      · intro ok
        cases indices with
        | nil => cases ok.indicesLength
        | cons j js =>
          obtain ⟨found,width,larger,new,tail⟩ := unpack.mp ok
          exact ⟨j,js,rfl,found,width,larger,new,ih.mpr tail⟩

theorem exact :
    ordered verify records expected = some indices ↔
      records.length = expected.length ∧ indices.length = expected.length ∧
      (expected.map Delivery.payload).Nodup ∧ indices.Pairwise (· < ·) ∧
      ∀ (i : Nat) (r : α) (d : Delivery) (j : Nat), records[i]? = some r →
        expected[i]? = some d → indices[i]? = some j → verify r d = some j ∧ j < 2^32 := by
  unfold ordered
  constructor
  · intro ok
    split at ok
    · have h := invariant.mp ok
      exact ⟨h.recordsLength,h.indicesLength,h.distinct,h.increasing,h.verified⟩
    · contradiction
  · rintro ⟨rows,count,unique,order,checked⟩
    rw [ite_eq_left rows]
    exact invariant.mpr ⟨rows,count,unique,order,checked,by simp,fun _ _ => rfl⟩

theorem position (ok : ordered verify records expected = some indices)
    (hit : expected[i]? = some d) :
    ∃ r j, records[i]? = some r ∧ indices[i]? = some j ∧ verify r d = some j ∧ j < 2^32 := by
  obtain ⟨rows,count,_,_,all⟩ := exact.mp ok
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
  have record := List.getElem?_eq_getElem (show i < records.length by rw [rows]; exact bound)
  have index := List.getElem?_eq_getElem (show i < indices.length by rw [count]; exact bound)
  exact ⟨_,_,record,index,all _ _ _ _ record hit index⟩

theorem noReplay {a b : Delivery} (ok : ordered verify records expected = some indices)
    (hi : expected[i]? = some a) (hj : expected[j]? = some b) (same : a.payload = b.payload) :
    i = j := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hi
  apply (exact.mp ok).2.2.1.eq_of_getElem?_eq (by rw [List.length_map]; exact bound)
  rw [List.getElem?_map,List.getElem?_map,hi,hj,Option.map_some,Option.map_some,same]

theorem replay {a b : Delivery} (hi : expected[i]? = some a) (hj : expected[j]? = some b)
    (different : i ≠ j) (same : a.payload = b.payload) :
    ordered verify records expected = none := by
  cases h : ordered verify records expected with
  | none => rfl
  | some _ => exact False.elim (different (noReplay h hi hj same))

theorem strict {a b : Nat} (ok : ordered verify records expected = some indices)
    (hi : indices[i]? = some a) (hj : indices[j]? = some b) (lt : i < j) :
    a < b := by
  obtain ⟨left,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨right,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (exact.mp ok).2.2.2.1.rel_getElem_of_lt left right lt

end SoraSwap.ReceiptOrder

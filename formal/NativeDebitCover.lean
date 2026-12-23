/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWallet

/-!
A finite list of protected balance keys covers an event trace exactly
when it has no duplicates, every listed account is protected, and every
protected move or burn has its full source key listed. Idle protected
keys are allowed. The resulting accounting is per asset definition and
counts gross payments, including self-transfers. The trace itself is an
input. This check does not authenticate it or authorize an operation.
-/
namespace SoraSwap.NativeDebitCover

open Iroha (AccountId AssetKey AssetDefId LedgerEvent)
open NativeWallet (paid volume)

variable {protect : AccountId → Bool} {keys : List AssetKey} {es : List LedgerEvent}
  {e : LedgerEvent} {k : AssetKey}

/-- Include even a zero-valued move or burn in the coverage check. -/
def source : LedgerEvent → Option AssetKey
  | .move src _ _ | .burn src _ => some src
  | _ => none

def covered (protect : AccountId → Bool) (keys : List AssetKey) (es : List LedgerEvent) : Bool :=
  decide keys.Nodup && keys.all (fun k => protect k.account) &&
    es.all fun e => (source e).all fun k => decide (protect k.account = true → k ∈ keys)

theorem covered_iff :
    covered protect keys es = true ↔
      keys.Nodup ∧ (∀ k ∈ keys, protect k.account = true) ∧
      ∀ e ∈ es, ∀ k, source e = some k → protect k.account = true → k ∈ keys := by
  simp only [covered,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Option.all_eq_true,
    and_assoc]

theorem included (ok : covered protect keys es = true)
    (seen : e ∈ es) (src : source e = some k) (guarded : protect k.account = true) :
    k ∈ keys := by
  exact (covered_iff.mp ok).2.2 e seen k src guarded

theorem duplicate (twice : 1 < keys.count k) :
    covered protect keys es = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.not_lt_of_le (List.nodup_iff_count.mp (covered_iff.mp ok).1 k) twice

theorem unprotected (listed : k ∈ keys) (outside : protect k.account = false) :
    covered protect keys es = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Bool.false_ne_true (outside.symm.trans ((covered_iff.mp ok).2.1 k listed))

theorem omitted (seen : e ∈ es) (src : source e = some k)
    (guarded : protect k.account = true) (absent : k ∉ keys) :
    covered protect keys es = false := by
  exact Bool.eq_false_iff.mpr fun ok => absent (included ok seen src guarded)

theorem refused_iff :
    covered protect keys es = false ↔
      (∃ k, 1 < keys.count k) ∨ (∃ k ∈ keys, protect k.account = false) ∨
      ∃ e ∈ es, ∃ k, source e = some k ∧ protect k.account = true ∧ k ∉ keys := by
  constructor
  · intro failed
    by_cases dup : ∃ k, 1 < keys.count k
    · exact .inl dup
    by_cases outside : ∃ k ∈ keys, protect k.account = false
    · exact .inr (.inl outside)
    right
    right
    apply Classical.byContradiction
    intro none
    have ok : covered protect keys es = true := by
      apply covered_iff.mpr
      refine ⟨List.nodup_iff_count.mpr (fun k => Nat.le_of_not_lt (fun h => dup ⟨k,h⟩)),?_,?_⟩
      · intro k hit
        cases h : protect k.account with
        | true => rfl
        | false => exact False.elim (outside ⟨k,hit,h⟩)
      · intro e hit k src guarded
        exact Classical.byContradiction fun absent => none ⟨e,hit,k,src,guarded,absent⟩
    exact Bool.false_ne_true (failed.symm.trans ok)
  · rintro (⟨_,twice⟩ | ⟨_,hit,outside⟩ | ⟨_,hit,_,src,guarded,absent⟩)
    · exact duplicate twice
    · exact unprotected hit outside
    · exact omitted hit src guarded absent

def gross (protect : AccountId → Bool) (d : AssetDefId) : LedgerEvent → Nat
  | .move src _ q | .burn src q =>
    if protect src.account = true ∧ src.definition = d then q else 0
  | _ => 0

def keysFor (d : AssetDefId) (keys : List AssetKey) :=
  keys.filter fun k => decide (k.definition = d)

theorem selected (ok : covered protect keys es = true) (d : AssetDefId)
    (seen : e ∈ es) (src : source e = some k) :
    k ∈ keysFor d keys ↔ protect k.account = true ∧ k.definition = d := by
  rw [keysFor,List.mem_filter,decide_eq_true_eq]
  exact and_congr_left' ⟨(covered_iff.mp ok).2.1 k,included ok seen src⟩

private theorem single (src : AssetKey) (q : Nat) (distinct : keys.Nodup) :
    (keys.map fun k => if k = src then q else 0).sum =
      if src ∈ keys then q else 0 := by
  induction keys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,List.sum_cons,ih tail]
    by_cases eq : x = src
    · subst x
      simp [absent]
    · simp [eq,Ne.symm eq]

private theorem zero (keys : List AssetKey) :
    (keys.map fun _ => 0 : List Nat).sum = 0 := by
  induction keys <;> simp_all

theorem event (ok : covered protect keys es = true) (d : AssetDefId) (seen : e ∈ es) :
    gross protect d e = ((keysFor d keys).map fun k => paid k e).sum := by
  have nd : (keysFor d keys).Nodup := (List.filter_sublist ..).nodup (covered_iff.mp ok).1
  cases e with
  | move src dst q | burn src q =>
    have hit := selected (k := src) ok d seen rfl
    simp only [gross,paid,single src q nd,hit]
  | _ => simp only [gross,paid,zero]

private theorem distribute (keys : List AssetKey) (e : LedgerEvent) (es : List LedgerEvent) :
    (keys.map fun k => volume (paid k) (e :: es)).sum =
      (keys.map fun k => paid k e).sum + (keys.map fun k => volume (paid k) es).sum := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [volume,List.map_cons,List.sum_cons]
    unfold volume
    omega

theorem account (ok : covered protect keys es = true) (d : AssetDefId)
    {part : List LedgerEvent} (inside : part ⊆ es) :
    volume (gross protect d) part =
      ((keysFor d keys).map fun k => volume (paid k) part).sum := by
  induction part with
  | nil => exact (zero _).symm
  | cons e rest ih =>
    have next := ih (fun _ h => inside (List.mem_cons_of_mem e h))
    rw [distribute,← next,← event ok d (inside List.mem_cons_self)]
    rfl

theorem exact_prefix (ok : covered protect keys es = true) (d : AssetDefId)
    {pre post : List LedgerEvent} (cut : es = pre ++ post) :
    volume (gross protect d) pre =
      ((keysFor d keys).map fun k => volume (paid k) pre).sum := by
  apply account ok
  rw [cut]
  exact List.subset_append_left _ _

theorem exact_total (ok : covered protect keys es = true) (d : AssetDefId) :
    volume (gross protect d) es =
      ((keysFor d keys).map fun k => volume (paid k) es).sum := by
  exact account ok d (fun _ h => h)

/-- Accounting fixtures only. No host execution is assumed. -/
theorem mixed :
    let p := fun a : AccountId => decide (a.id < 2)
    let a : AssetKey := ⟨⟨0⟩,⟨7⟩,.global⟩
    let b : AssetKey := ⟨⟨0⟩,⟨7⟩,.dataspace ⟨5⟩⟩
    let c : AssetKey := ⟨⟨1⟩,⟨7⟩,.global⟩
    let d : AssetKey := ⟨⟨0⟩,⟨8⟩,.global⟩
    let other : AssetKey := ⟨⟨2⟩,⟨7⟩,.global⟩
    let xs : List LedgerEvent := [.move a a 3,.burn b 4,.move c a 6,.mint a 20,
      .move other c 9,.burn d 2,.move a a 3]
    covered p [d,b,c,a] xs = true ∧
    volume (gross p ⟨7⟩) (xs.take 2) = 7 ∧
    volume (gross p ⟨7⟩) xs = 16 ∧ volume (gross p ⟨8⟩) xs = 2 ∧
    ((keysFor ⟨7⟩ [d,b,c,a]).map fun k => volume (paid k) xs) = [4,6,6] := by
  decide +kernel

theorem boundaries :
    let p := fun a : AccountId => decide (a.id = 0)
    let a : AssetKey := ⟨⟨0⟩,⟨7⟩,.global⟩
    let b : AssetKey := ⟨⟨0⟩,⟨7⟩,.dataspace ⟨5⟩⟩
    let other : AssetKey := ⟨⟨1⟩,⟨7⟩,.global⟩
    covered p [] [.move other a 1,.mint b 3] = true ∧
    covered p [a,b] [] = true ∧ covered p [a,a] [] = false ∧
    covered p [other] [] = false ∧ covered p [a] [.burn b 0] = false ∧
    covered p [a] [.move b b 2] = false ∧ covered p [b] [.burn a 3] = false := by
  decide +kernel

end SoraSwap.NativeDebitCover

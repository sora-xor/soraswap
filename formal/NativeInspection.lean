/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCompactResult

/-!
Independent verification of the compact record. This result assumes no
signer, trusted producer or handler chain. It concerns the supplied data.
Attribution to a real request still needs NativeCompact.verified.
-/
namespace SoraSwap.NativeCompact

open NativeSlice (rows orders Order kind admissible)
open NativeEffects (Segment trace principal)
open NativePosting (auxiliary mark)
open NativeReadSet (take restore)
open AssetPath (Site Rule Runs Allowed Certified)
open AssetAccess (Entry)

variable {entries : List Entry} {table : List Rule} {out : Record}

/-- Every opening ledger that gives the supplied readings admits this
    trace and has zero auxiliary debits for every asset key. -/
def Replayable (rs : List Segment) (source : Iroha.Ledger) : Prop :=
  (∃ final, Iroha.replay (trace rs) source = .ok final) ∧
    ∀ key, auxiliary Native.debit key source (mark rs) = 0

def Conforms (entries : List Entry) (table : List Rule) (x : Order) : Prop :=
  x.1 ∈ entries ∧ ∃ r ∈ table, r.entry = x.1 ∧
    ∃ word, word ≠ [] ∧ Runs x.1.name r.body word ∧
      x.2.mapM kind = some (word.map Site.kind) ∧ Allowed x.1 (word.map Site.kind)

/-- The existence requirement prevents a malformed snapshot from
    satisfying the universal condition vacuously. -/
structure Valid (entries : List Entry) (table : List Rule) (out : Record) : Prop where
  opening : ∃ l, take (trace (rows out.groups)) l = out.opening
  every : ∀ l, take (trace (rows out.groups)) l = out.opening → Replayable (rows out.groups) l
  calls : ∀ x ∈ orders out.groups, Conforms entries table x

theorem order_iff (cert : Certified entries table) (x : Order) :
    admissible table x = true ↔ Conforms entries table x := by
  constructor
  · intro h
    unfold admissible at h
    split at h
    · contradiction
    · rename_i ks eq
      obtain ⟨ne,ok⟩ := Bool.and_eq_true_iff.mp h
      simp only [AssetPath.matchesRule,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨r,mem,same,accepted⟩ := ok
      obtain ⟨word,path,rfl⟩ := (AssetPath.accepts_iff ..).mp accepted
      refine ⟨?_,r,mem,same,word,?_,?_,eq,?_⟩
      · rw [← cert.inventory]
        exact List.mem_map.mpr ⟨r,mem,same⟩
      · intro empty
        simp [empty] at ne
      · rw [← same]
        exact path
      · rw [← same]
        exact r.allowed (List.all_eq_true.mp cert.checks _ mem) path
  · rintro ⟨_,r,mem,same,w,ne,path,kinds,_⟩
    rw [admissible,kinds]
    simp only [Bool.and_eq_true,AssetPath.matchesRule,List.any_eq_true,decide_eq_true_eq]
    refine ⟨by simp [ne],r,mem,same,?_⟩
    exact (AssetPath.accepts_iff ..).mpr ⟨w,by rw [same]; exact path,rfl⟩

theorem check_iff (rs : List Segment) (l : Iroha.Ledger) :
    NativeEffectCheck.check l rs (principal rs) (fun _ => 0) = true ↔ Replayable rs l := by
  simp [NativeEffectCheck.check_iff,Replayable]

theorem inspect_valid (cert : Certified entries table) :
    inspect table out = true ↔ Valid entries table out := by
  simp only [inspect,canonical,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,order_iff cert]
  constructor
  · rintro ⟨⟨ok,paths⟩,ledger⟩
    refine ⟨⟨restore out.opening,ok⟩,fun l same => ?_,paths⟩
    rw [← same,NativeReadSet.check] at ledger
    exact (check_iff ..).mp ledger
  · intro h
    have ok := (NativeReadSet.canonical _ _).mpr h.opening
    exact ⟨⟨ok,h.calls⟩,(check_iff ..).mpr (h.every _ ok)⟩

/-- An empty record can be locally consistent for any route table.
    Independent replay cannot authenticate its completeness. -/
theorem empty (table : List Rule) : inspect table ⟨[],⟨[],[],[],[]⟩⟩ = true := by
  rfl

theorem reject_gap (table : List Rule) (e : Entry) (out : Record) :
    inspect table { out with groups := (e,[]) :: out.groups } = false := by
  simp [inspect,orders,admissible,principal]

theorem reject_duplicate (table : List Rule) (out : Record) (k : Iroha.AssetKey) (v old : Option Nat)
    (twice : (k,old) ∈ out.opening.bal) :
    inspect table { out with opening := { out.opening with bal := (k,v) :: out.opening.bal } } =
      false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have canon := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1
  have dedup (es : List Iroha.LedgerEvent) (w : NativeReadSet.Snapshot)
      (eq : take es (restore w) = w) : (w.bal.map Prod.fst).Nodup := by
    rw [← eq]
    exact (NativeReadSet.exact_select _ _).1
  have unique : (((k,v) :: out.opening.bal).map Prod.fst).Nodup := dedup _ _ canon
  exact (List.nodup_cons.mp unique).1 (List.mem_map.mpr ⟨(k,old),twice,rfl⟩)

end SoraSwap.NativeCompact

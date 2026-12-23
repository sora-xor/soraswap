/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanExecution

/-!
Read a typed snapshot at the private planner boundary. Prices, reserve
rows and links use physical signed bin IDs. The model uses increasing
coordinates in both directions. The active bin may be a retired anchor.
Loading checks the full declared domain before exposing total functions.
It does not describe the order of queries during an individual swap.
-/
namespace SoraSwap.CodePlanSnapshot
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePlanHelper (Links Reserves Scale precision reserve adjacent neighbor)
open BinCache (orient)
open SwapArithmetic (Snapshot)
open SwapExecution (Pool)

/-- The asset map resolves the BaseAsset and QuoteAsset slots 56 and 58.
    The price map is the decoded BinPrice field at slot 7. -/
structure Host where
  asset : Nat → Nat
  definition : Nat → Option Scale
  price : Int → Option Nat
  reserves : Reserves
  links : Links

structure Matches (h : Host) (p : Pool) : Prop where
  base : h.definition (h.asset 58) = some p.cfg.baseScale
  quote : h.definition (h.asset 60) = some p.cfg.quoteScale
  active : (h.price (orient p.cfg.baseInput p.active)).isSome = true ↔ p.active ∈ p.ids
  prices : ∀ k ∈ p.ids, h.price (orient p.cfg.baseInput k) = some (p.read k).price
  reserves : ∀ k ∈ p.ids,
    (h.reserves 18 (orient p.cfg.baseInput k)).getD 0 = (p.read k).base ∧
    (h.reserves 20 (orient p.cfg.baseInput k)).getD 0 = (p.read k).quoteReserve
  links : ∀ k, k ∈ p.ids ∨ k = p.active →
    neighbor h.links p.cfg.baseInput (orient p.cfg.baseInput k) =
      orient p.cfg.baseInput (p.step k)

def row (f : File) (d : Bool) (h : Host) (k : Int) : Option Snapshot := do
  let id := orient d k
  let price ← h.price id
  if pos : 0 < price then
    let base ← reserve f h.reserves true id
    let quoteSide ← reserve f h.reserves false id
    return ⟨price,pos,base,quoteSide⟩
  else none

def move (f : File) (d : Bool) (h : Host) (k : Int) :=
  (adjacent f h.links d (orient d k)).map (orient d)

def ready (f : File) (p : Pool) (h : Host) :=
  precision f (h.definition (h.asset 58)) == some (p.cfg.baseScale.getD 28).val &&
  precision f (h.definition (h.asset 60)) == some (p.cfg.quoteScale.getD 28).val &&
  (h.price (orient p.cfg.baseInput p.active)).isSome == decide (p.active ∈ p.ids) &&
  p.ids.all (fun k => (row f p.cfg.baseInput h k).isSome) &&
  (p.active :: p.ids).all (fun k => (move f p.cfg.baseInput h k).isSome)

def load (f : File) (p : Pool) (h : Host) : Option Pool :=
  if ready f p h then
    some {p with
      read := fun k => (row f p.cfg.baseInput h k).getD ⟨1,by decide,0,0⟩
      step := fun k => (move f p.cfg.baseInput h k).getD BinIndex.last}
  else none

variable {x : Loaded} {p : Pool} {h : Host}

/-- Even without a matching model, success rules out either fallback
    on the planner's read domain. An omitted reserve is decoded as zero
    by the corresponding private helper. -/
theorem checked {f : File} {t : Pool} (ok : load f p h = some t) :
    precision f (h.definition (h.asset 58)) = some (p.cfg.baseScale.getD 28).val ∧
    precision f (h.definition (h.asset 60)) = some (p.cfg.quoteScale.getD 28).val ∧
    ((h.price (orient p.cfg.baseInput p.active)).isSome = true ↔ p.active ∈ p.ids) ∧
    (∀ k ∈ p.ids, row f p.cfg.baseInput h k = some (t.read k)) ∧
    (∀ k, k ∈ p.ids ∨ k = p.active → move f p.cfg.baseInput h k = some (t.step k)) := by
  unfold load at ok
  split at ok
  · rename_i valid
    cases ok
    simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at valid
    obtain ⟨⟨⟨⟨base,quoteSide⟩,active⟩,rows⟩,links⟩ := valid
    refine ⟨base,quoteSide,by rw [active,decide_eq_true_eq],?_,?_⟩
    · intro k mem
      obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp (rows k mem)
      simp [eq]
    · intro k live
      obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp (links k (List.mem_cons.mpr live.symm))
      simp [eq]
  · contradiction

theorem readLive (image : Checked x) (ok : Matches h p) (k : Int) (live : k ∈ p.ids) :
    row x.file p.cfg.baseInput h k = some (p.read k) := by
  obtain ⟨base,quoteSide⟩ := ok.reserves k live
  simp [row,ok.prices k live,(p.read k).positive,CodePlanHelper.reserves image.planner,
    base,quoteSide]

theorem follow (image : Checked x) (links : BinIndex.Valid p.ids p.active p.step)
    (ok : Matches h p) (k : Int) (live : k ∈ p.ids ∨ k = p.active) :
    move x.file p.cfg.baseInput h k = some (p.step k) := by
  rw [move,CodePlanHelper.directed image.planner h.links p links k live (ok.links k live)]
  cases p.cfg.baseInput <;> simp [orient]

theorem loaded {x : Loaded} (image : Checked x) {p : Pool}
    (links : BinIndex.Valid p.ids p.active p.step) {h : Host} (ok : Matches h p) :
    ∃ read step, load x.file p h = some {p with read, step} ∧
      (∀ k ∈ p.ids, read k = p.read k) ∧
      (∀ k, k ∈ p.ids ∨ k = p.active → step k = p.step k) := by
  have active : (h.price (orient p.cfg.baseInput p.active)).isSome = decide (p.active ∈ p.ids) :=
    Bool.eq_iff_iff.mpr (by rw [ok.active,decide_eq_true_eq])
  have valid : ready x.file p h = true := by
    simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨⟨⟨⟨?_,?_⟩,active⟩,?_⟩,?_⟩
    · rw [CodePlanHelper.digits image.planner,ok.base]; rfl
    · rw [CodePlanHelper.digits image.planner,ok.quote]; rfl
    · intro k mem
      rw [readLive image ok k mem]
      rfl
    · intro k mem
      rw [follow image links ok k (List.mem_cons.mp mem).symm]
      rfl
  rw [load,ite_eq_left valid]
  refine ⟨_,_,rfl,?_,?_⟩
  · intro k mem
    simp [readLive image ok k mem]
  · intro k live
    simp [follow image links ok k live]

end SoraSwap.CodePlanSnapshot

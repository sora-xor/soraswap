/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedReceipt

/-! Selected post-state rows for a pinned Global block. The caller
supplies the exact selection and the trusted schema directory predicate.
Only these positions are authenticated by this lane. -/
namespace SoraSwap.KeyedRows
open KeyedReceipt (Cut Pin)
open KeyedWorld (Position World root Routed)
open KeyedRank (Proof)
open KeyedPoint (Exact Trust)
open StateRoot (Bytes Word)

structure Claim where
  position : Position
  value : Option Bytes
  proof : Proof

structure Bundle where
  height : Nat
  header : Word
  schema : Word
  claims : List Claim

def valid (allowed : Position → Bool) (p : Position) :=
  allowed p && p.valid && p.table.length ≤ 256 && p.key.length ≤ 4096

def check (cut : Cut) (allowed : Position → Bool) (wanted : List Position) (b : Bundle) :=
  cut.global && decide (2 ≤ b.height ∧ b.height = cut.pin.height ∧
    b.header = cut.pin.header ∧ b.schema = cut.pin.schema ∧
    0 < wanted.length ∧ wanted.length ≤ 32 ∧ wanted.Pairwise Position.before ∧
    b.claims.map Claim.position = wanted) &&
  b.claims.all fun x => valid allowed x.position &&
    KeyedPoint.verify b.schema cut.result x.position x.value x.proof

def Safe (cut : Cut) (db : World) (b : Bundle) :=
  cut.result = root cut.pin.schema db ∧ Routed db ∧
  ∀ x ∈ b.claims, Trust cut.pin.schema db x.position x.value x.proof

structure Verified (cut : Cut) (db : World) (allowed : Position → Bool)
    (wanted : List Position) (b : Bundle) : Prop where
  global : cut.global = true
  selected : 2 ≤ b.height ∧ b.height = cut.pin.height ∧
    b.header = cut.pin.header ∧ b.schema = cut.pin.schema
  bounded : 0 < wanted.length ∧ wanted.length ≤ 32
  ordered : wanted.Pairwise Position.before
  exactKeys : b.claims.map Claim.position = wanted
  claims : ∀ x ∈ b.claims, valid allowed x.position = true ∧ Exact db x.position x.value

variable {cut : Cut} {db : World} {allowed : Position → Bool}
  {wanted : List Position} {b : Bundle}

theorem checked (safe : Safe cut db b) (ok : check cut allowed wanted b = true) :
    Verified cut db allowed wanted b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨global,h,height,block,schema,size,bound,ord,eq⟩,all⟩ := ok
  refine ⟨global,⟨h,height,block,schema⟩,⟨size,bound⟩,ord,eq,?_⟩
  intro x mem
  obtain ⟨validKey,value⟩ := all x mem
  rw [safe.1,schema] at value
  exact ⟨validKey,KeyedPoint.checked safe.2.1 (safe.2.2 _ mem) value⟩

theorem requested (pass : Verified cut db allowed wanted b) (p : Position) (i : Nat)
    (hit : wanted[i]? = some p) :
    ∃ x, b.claims[i]? = some x ∧ x.position = p ∧ Exact db p x.value := by
  rw [← pass.exactKeys,List.getElem?_map] at hit
  obtain ⟨x,atIndex,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨x,atIndex,rfl,(pass.claims x (List.mem_of_getElem? atIndex)).2⟩

/-- The private projection retains only positions and values. It omits
witnesses and counts. Disclosure still needs separate authorization. -/
def originals (b : Bundle) := b.claims.map fun x => (x.position,x.value)

theorem disclosure (pass : Verified cut db allowed wanted b) :
    (originals b).map Prod.fst = wanted ∧
    ∀ item ∈ originals b, item.1 ∈ wanted ∧ Exact db item.1 item.2 := by
  constructor
  · simpa [originals,Function.comp_def] using pass.exactKeys
  · intro item mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    rw [← pass.exactKeys]
    exact ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,(pass.claims x hx).2⟩

/-- Changes outside the request, including different proof siblings
and roots, cannot alter the approved projection of valid responses. -/
theorem privateView {other : Cut} {db' : World} {b' : Bundle}
    (left : Verified cut db allowed wanted b) (right : Verified other db' allowed wanted b')
    (ordered : KeyedWorld.Ordered db)
    (agree : ∀ r : KeyedWorld.Row, r.pos ∈ wanted →
      (r ∈ KeyedWorld.rows db ↔ r ∈ KeyedWorld.rows db')) :
    originals b = originals b' := by
  have lengths := congrArg List.length (left.exactKeys.trans right.exactKeys.symm)
  simp only [List.length_map] at lengths
  apply List.ext_getElem
  · simp [originals,lengths]
  intro i h h'
  have hi : i < wanted.length := by rw [← left.exactKeys]; simpa [originals] using h
  have mem := List.getElem_mem hi
  obtain ⟨x,l,hx,lv⟩ := requested left _ i (List.getElem?_eq_getElem hi)
  obtain ⟨y,r,hy,rv⟩ := requested right _ i (List.getElem?_eq_getElem hi)
  have same : x.value = y.value := by
    cases vx : x.value <;> cases vy : y.value <;> rw [vx] at lv <;> rw [vy] at rv
    · exact False.elim (lv _ ((agree _ mem).mpr rv) rfl)
    · exact False.elim (rv _ ((agree _ mem).mp lv) rfl)
    · exact congrArg (fun z => some z.data)
        (KeyedPages.unique ordered lv ((agree _ mem).mpr rv) rfl)
  simp only [originals,List.getElem_map,(List.getElem?_eq_some_iff.mp l).choose_spec,
    (List.getElem?_eq_some_iff.mp r).choose_spec,hx,hy,same]

end SoraSwap.KeyedRows

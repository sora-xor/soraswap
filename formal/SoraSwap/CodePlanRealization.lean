/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanLoaded

/-!
Every venue admits an explicit host snapshot. The witness orients the
physical keys, omits sentinel links and zero reserves, and resolves
distinct base and quote asset definitions. Any matching host gives the
same settlement, even when unrelated fields differ from this witness.
-/
namespace SoraSwap.CodePlanRealization
open CodePlanSnapshot (Host)
open CodePlanLoaded (Bound prepare)
open CodeFillBatch (Payment)
open CodePoolSettlement (venue)
open CodePoolApproval (caller)
open SwapHistory (turn)
open SwapIntent (Venue)
open BinCache (orient)

def encode (n : Nat) : Option Nat := if n = 0 then none else some n

def maps {n : Nat} (v : Venue n) : Host :=
  let p := v.pool
  let key := orient v.base
  { asset := fun i => if i = 58 then v.asset true else v.asset false
    definition := fun a => if a = v.asset true then some p.cfg.baseScale
      else if a = v.asset false then some p.cfg.quoteScale else none
    price := fun id => if key id ∈ p.ids then some (p.read (key id)).price else none
    reserves := fun field id =>
      let row := p.read (key id)
      if field = 18 then encode row.base else if field = 20 then encode row.quoteReserve else none
    links := fun field id =>
      let k := p.step (key id)
      if field = (if v.base then 25 else 26) ∧ k ≠ BinIndex.last then some (key k) else none }

theorem inverse (base : Bool) (k : Int) : orient base (orient base k) = k := by
  cases base <;> simp [orient]

theorem zero (n : Nat) : (encode n).getD 0 = n := by
  by_cases absent : n = 0 <;> simp [encode,absent]

theorem bound {n : Nat} (v : Venue n) : Bound (maps v) v := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [maps]
  · simp [maps,Ne.symm v.distinct]
  · by_cases live : v.pool.active ∈ v.pool.ids <;> simp [maps,Venue.base,inverse,live]
  · intro k mem
    simp [maps,Venue.base,inverse,mem]
  · intro k _
    simp [maps,Venue.base,inverse,zero]
  · intro k _
    simp only [maps,Venue.base,inverse,CodePlanHelper.neighbor]
    by_cases dir : v.pool.cfg.baseInput = true <;> by_cases last : v.pool.step k = BinIndex.last <;>
      simp [dir,last,orient] <;> rfl

def stage (a : Payment) (h : Host) :=
  let v := venue a.h a.s
  (prepare a.x.file a.e h v (caller v a.s.route a.s.amounts) (a.handle a.t)
    a.s.amounts.amount a.s.amounts.minimum a.s.route.full a.old a.r (turn v.base a.u.inventory)).map
    (CodePoolReceipt.wrap v a.s.route a.s.amounts)

theorem staged (a : Payment) {h : Host} (ok : Bound h (venue a.h a.s)) :
    stage a h = CodePlanSettlement.stage a := by
  simp only [stage,CodePlanSettlement.stage,CodePlanLoaded.prepared a.image a.snap a.region ok]

theorem realized (a : Payment) :
    (∃ h, Bound h (venue a.h a.s)) ∧
    ∀ h, Bound h (venue a.h a.s) → stage a h = CodePlanSettlement.stage a :=
  ⟨⟨_,bound _⟩,fun _ ok => staged a ok⟩

end SoraSwap.CodePlanRealization

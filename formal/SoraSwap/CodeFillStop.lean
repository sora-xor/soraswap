/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillAttempt

/-!
The first fee-bearing row with zero shares is the last row read by
a refused posting. Its four payload words are included. No later
row is read. The same address bounds apply in both outcomes.
-/
namespace SoraSwap.CodeFillStop
open CodeImage (File)
open CodeFillImage (Verified)
open CodeFillRun (execute Result)
open CodeFillAttempt (touched observe observed Observation)
open CodeFillCredit (Ready)
open CodeFillResult (Funded addresses)
open FillHeap (Allocated Represents Heap addr bytes)
open FillReader (Reg)
open SwapFees (Inventory)
open SwapExecution (Write)

variable {f g : File} {b a : Nat} {d : Bool} {s : Inventory} {ws : List Write}
  {m m' : Heap} {r r' : Reg} {k : Int}

theorem limit (d : Bool) (s : Inventory) (ws : List Write) : touched d s ws ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w tail ih =>
    rw [touched,List.length_cons]
    split <;> omega

theorem first (bad : ¬ Funded d s ws) :
    ∃ l w r, ws = l ++ w :: r ∧ Funded d s l ∧ w.fee ≠ 0 ∧ (s w.key d).total = 0 ∧
      touched d s ws = l.length+1 := by
  induction ws with
  | nil => simp [Funded] at bad
  | cons w ws ih =>
    by_cases ready : Ready d w s
    · have other : ¬ Funded d s ws := fun ok => bad (by simp [Funded,ready]; exact ok)
      obtain ⟨l,t,r,eq,funded,fee,zero,len⟩ := ih other
      exact ⟨w::l,t,r,by simp [eq],by simp [Funded,ready]; exact funded,fee,zero,
        by rw [touched,ite_eq_left ready,len,List.length_cons]; omega⟩
    · have no : w.fee ≠ 0 ∧ (s w.key d).total = 0 := by simpa [Ready] using ready
      exact ⟨[],w,ws,rfl,by simp [Funded],no.1,no.2,by simp [touched,ready]⟩

theorem stopped (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (fail : execute f d m r k s = none) :
    ∃ l w tail, ws = l ++ w :: tail ∧ Funded d s l ∧ w.fee ≠ 0 ∧ (s w.key d).total = 0 ∧
      observe f d m r k s = some (List.range' (b+16) (4*(l.length+1)) 8,none) := by
  have bad : ¬ Funded d s ws := by
    intro funds
    have ran := (CodeFillResult.accepted ok region ptr rep k).mpr ⟨funds,rfl⟩
    rw [fail] at ran
    contradiction
  obtain ⟨l,w,tail,split,paid,fee,zero,len⟩ := first bad
  exact ⟨l,w,tail,split,paid,fee,zero,by rw [observed ok region ptr rep,len,fail]⟩

theorem bounded (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) {xs : List Nat} {out : Option Result}
    (seen : observe f d m r k s = some (xs,out)) :
    xs.Nodup ∧ xs.length ≤ 4*ws.length ∧
    (∀ i j, j < 4 → (addr b i j ∈ xs ↔ i < touched d s ws)) ∧
    ∀ x ∈ xs, x % 8 = 0 ∧ b+16 ≤ x ∧ x+8 ≤ b+16+32*ws.length ∧
      x+8 ≤ b+bytes ∧ x+8 ≤ 2^64 := by
  have size := limit d s ws
  rw [observed ok region ptr rep,Option.some.injEq,Prod.mk.injEq] at seen
  obtain ⟨rfl,_⟩ := seen
  refine ⟨List.nodup_range' 8,by rw [List.length_range']; omega,?_⟩
  have shape := CodeFillBounds.span b 0 (touched d s ws)
  rw [Nat.mul_zero,Nat.add_zero] at shape
  rw [← shape]
  constructor
  · intro i j field
    rw [CodeFillBounds.member]
    constructor
    · rintro ⟨row,col,live,small,eq⟩
      rw [((FillHeap.distinct field small).mp eq).1]
      exact live
    · exact fun live => ⟨i,j,live,field,rfl⟩
  · intro x mem
    obtain ⟨i,j,live,field,rfl⟩ := (CodeFillBounds.member _ _ _).mp mem
    have fits : ws.length ≤ 64 := rep.live.2.1
    obtain ⟨aligned,lo,hi,_⟩ := FillHeap.address region (by omega : i < 64) field
    exact ⟨aligned,lo,by unfold addr; omega,hi,Nat.le_trans hi region.2.2⟩

def relative (b : Nat) (obs : Observation) :=
  (obs.1.map (fun x => x-b),obs.2.map (CodeFillBounds.relative b))

theorem independent (left : Verified f) (right : Verified g) (region : Allocated b)
    (other : Allocated a) (ptr : r 6 = .raw b) (ptr' : r' 6 = .raw a)
    (rep : Represents b m ws) (rep' : Represents a m' ws)
    (d : Bool) (k : Int) (s : Inventory) :
    (observe f d m r k s).map (relative b) = (observe g d m' r' k s).map (relative a) := by
  simp only [observed left region ptr rep,observed right other ptr' rep',Option.map_some,relative]
  rw [CodeFillBounds.relocated left right region other ptr ptr' rep rep']
  congr 2
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_map,List.getElem_range',List.getElem_range']
    omega

end SoraSwap.CodeFillStop

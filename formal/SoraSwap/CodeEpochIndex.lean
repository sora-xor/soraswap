/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochPrefix
import SoraSwap.CodeEpochSigned

/-! Use only the archive selected by the order ID, with the paid IDs
before the settlement. The capacity scan stops at the first target. -/
namespace SoraSwap.CodeEpochIndex
open CodeEpochPrefix
open CodeC10Policy (Loaded)
open CodeEpochBlocks (load)
open AuctionArchives (Archive Closed)
open AuctionBook.Projection (Row)
open AuctionEpoch (current)
open AuctionSettlement (Slot)
open AuctionSettlement.Projection (prior)

variable {n : Nat} {x : Loaded} {b : Archive n} {p : AuctionClose.Pool n}
  {id j : Nat} {o : Row n} {paid : List Nat} {a : Answers}

def item (epoch : Nat) (paid : List Nat) (r : Row n) : Item :=
  ⟨r.id,epoch,current paid r⟩

def request (b : Archive n) (paid : List Nat) (id : Nat) (bid : Bool) : Search :=
  ⟨id,b.config.epoch,b.config.first,bid,b.epoch,fun k =>
    if k < b.config.first then none
    else (b.book.rows[k-b.config.first]?).map (item b.config.epoch paid)⟩

def earlier (b : Archive n) (paid : List Nat) (i : Nat) :=
  (b.book.rows.take i).map (current paid)

theorem ordered {s : Search} {pre post : List (Row n)}
    (rows : ∀ i r, (pre ++ o :: post)[i]? = some r →
      s.index (s.first + (j+i)) = some (item s.epoch paid r))
    (other : ∀ r ∈ pre, r.id ≠ s.key) (same : o.id = s.key)
    (bound : j + pre.length < 64) : Located s j (pre.map (current paid)) := by
  induction pre generalizing j with
  | nil => exact .here bound (rows 0 o rfl) same
  | cons r pre ih =>
    rw [List.length_cons] at bound
    refine .earlier (by omega) (rows 0 r rfl) (other r List.mem_cons_self) rfl (ih ?_ ?_ ?_)
    · intro i t used
      rw [show j+1+i = j+(i+1) by omega]
      exact rows (i+1) t used
    · exact fun t mem => other t (List.mem_cons_of_mem _ mem)
    · omega

theorem first (closed : Closed p b) (lookup : b.book.lookup id = some (o,j))
    (live : o.slot.status = 1) :
    Located (request b paid id o.slot.bid) 0 (earlier b paid j) := by
  obtain ⟨_,_,_,_,_,_,history,_⟩ := closed
  obtain ⟨bound,same,l,r,split,size,other,_⟩ := AuctionBook.locate history lookup live
  unfold earlier
  rw [split,← size,List.take_left]
  apply ordered (o := o) (post := r) _ other same (by omega)
  intro i row used
  simp [request,split,used]

theorem measured (ok : CodeEpochImage.Checked x) (closed : Closed p b)
    (lookup : b.book.lookup id = some (o,j)) (live : o.slot.status = 1)
    (reads : Faithful (request b paid id o.slot.bid) a) :
    scan (load x.file) a = some (prior b.epoch o.slot.bid (earlier b paid j)) :=
  (CodeEpochPrefix.exact ok reads).mpr ⟨_,first closed lookup live,rfl⟩

end SoraSwap.CodeEpochIndex

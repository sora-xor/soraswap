/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillShape
import SoraSwap.CodeFillBounds

/-!
Ordered stores to the allocated fill list. The count word is written
once per append. Payload words are written only once across the whole
list, even when several records have the same bin key.
-/
namespace SoraSwap.CodePlanHeap
open FillHeap (Heap Word Allocated Represents addr bytes)
open FillShape (Stores writes applyStores)
open FillReader (reads)
open SwapExecution (Write)

def stores (b : Nat) : Nat → List Write → Stores
  | _, [] => []
  | i, w :: ws => writes b i w ++ stores b (i+1) ws

def produce (b : Nat) (old : Heap) (ws : List Write) :=
  applyStores (FillHeap.init b old) (stores b 0 ws)

def payload (b : Nat) (ops : Stores) := (ops.map Prod.fst).filter (· != b)

variable {b i : Nat} {m : Heap} {ws : List Write}

theorem untouched (ops : Stores) (m : Heap) (x : Nat) (outside : x ∉ ops.map Prod.fst) :
    applyStores m ops x = m x := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    rw [applyStores,List.foldl_cons,← applyStores,ih _ outside.2]
    exact ite_eq_right outside.1

/-- Up to and including the fee store, the count, capacity and all
    preceding rows are unchanged. Only the fifth store publishes the row. -/
theorem pending (b i : Nat) (w : Write) (m : Heap) (n : Nat) (partialRow : n ≤ 4) :
    ∀ x, x < b + 16 + 32*i → applyStores m ((writes b i w).take n) x = m x := by
  intro x before
  apply untouched
  rw [List.map_take,← Nat.min_eq_left partialRow,← List.take_take]
  intro hit
  have word := List.mem_of_mem_take hit
  simp [writes,addr] at word
  omega

theorem ordered (region : Allocated b) (room : i < 64) (m : Heap) (w : Write) :
    let ops := writes b i w
    FillShape.check b i ops = some w ∧
    ops.map Prod.fst = reads b i ++ [b] ∧ (ops.map Prod.fst).Nodup ∧
    (∀ x ∈ ops.map Prod.fst, x % 8 = 0 ∧ b ≤ x ∧ x+8 ≤ b+bytes ∧
      x+8 ≤ 2^64 ∧ x ≠ b+8) ∧
    applyStores m (ops.take 4) = FillHeap.row b m i w ∧
    applyStores m ops = FillHeap.commit b m i w := by
  refine ⟨FillShape.accepted.mpr ⟨room,rfl⟩,rfl,?_,?_,rfl,rfl⟩
  · simp [writes,addr]
    omega
  · intro x hit
    simp [writes,addr] at hit
    unfold Allocated bytes at region
    unfold bytes
    omega

theorem sequence (b i : Nat) (ws : List Write) :
    (stores b i ws).length = 5 * ws.length ∧
    payload b (stores b i ws) = CodeFillResult.addresses b i ws.length := by
  induction ws generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨size,tail⟩ := ih (i+1)
    rw [stores,List.length_append,size,List.length_cons,CodeFillResult.addresses]
    refine ⟨by simp [writes]; omega,?_⟩
    have head : payload b (writes b i w) = reads b i := by
      have far (j : Nat) : addr b i j ≠ b := by unfold addr; omega
      simp [payload,writes,reads,far]
    unfold payload at *
    rw [List.map_append,List.filter_append,head,tail]

/-- Each represented word is determined individually. In particular
    the old contents of stale slots cannot survive in a live field. -/
theorem typed (rep : Represents b m ws) (live : i < ws.length) :
    (reads b i).map m = [.integer ws[i].key,.quantity ws[i].base,
      .quantity ws[i].quoteReserve,.quantity ws[i].fee] := by
  have lookup := rep.live.2.2 i
  have bound : i < 64 := Nat.lt_of_lt_of_le live rep.live.2.1
  simp only [FillBuffer.read,FillHeap.view,live,bound,and_self,ite_true,
    List.getElem?_eq_getElem live] at lookup
  unfold FillHeap.fields at lookup
  simp only [reads,List.map_cons,List.map_nil]
  repeat' first | split at lookup | contradiction
  simp_all
  rw [← lookup]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem published (rep : Represents b m ws) (more : List Write)
    (room : ws.length + more.length ≤ 64) :
    FillHeap.publish b m more = some (applyStores m (stores b ws.length more)) := by
  induction more generalizing ws m with
  | nil => rfl
  | cons w more ih =>
    simp only [List.length_cons] at room
    obtain ⟨t,done,next,_⟩ := FillHeap.appended rep (by omega) w
    rw [FillHeap.publish,done,Option.bind_eq_bind,Option.bind_some,ih next (by simp; omega),
      List.length_append,List.length_singleton,stores,applyStores,applyStores,List.foldl_append]
    simp [FillHeap.push,rep.count,show ws.length < 64 by omega] at done
    subst t
    rfl

structure Written (b : Nat) (old : Heap) (ws : List Write) (m : Heap) : Prop where
  published : FillHeap.publish b (FillHeap.init b old) ws = some m
  rep : Represents b m ws
  payload : CodePlanHeap.payload b (stores b 0 ws) = List.range' (b+16) (4*ws.length) 8
  unique : (CodePlanHeap.payload b (stores b 0 ws)).Nodup
  access : ∀ x ∈ (stores b 0 ws).map Prod.fst, x % 8 = 0 ∧ b ≤ x ∧
    x+8 ≤ b+16+32*ws.length ∧ x+8 ≤ b+bytes ∧ x+8 ≤ 2^64 ∧ x ≠ b+8
  outside : ∀ x, x ≠ b → x ≠ b+8 → x ∉ CodeFillResult.addresses b 0 ws.length → m x = old x

theorem produced (region : Allocated b) (old : Heap) (room : ws.length ≤ 64) :
    Written b old ws (produce b old ws) := by
  have empty := FillHeap.empty b old
  have done : FillHeap.publish b (FillHeap.init b old) ws = some (produce b old ws) :=
    published empty ws (by simpa)
  obtain ⟨t,ok,rep,_⟩ := FillHeap.stores empty ws (by simpa)
  rw [done] at ok
  cases ok
  have exactWords := (sequence b 0 ws).2
  have span := exactWords.trans (CodeFillBounds.span b 0 ws.length)
  simp only [Nat.mul_zero,Nat.add_zero] at span
  have location (x : Nat) (hit : x ∈ (stores b 0 ws).map Prod.fst) (ne : x ≠ b) :
      x ∈ CodeFillResult.addresses b 0 ws.length := by
    rw [← exactWords]
    exact List.mem_filter.mpr ⟨hit,bne_iff_ne.mpr ne⟩
  refine ⟨done,by simpa using rep,span,by rw [span]; exact List.nodup_range' 8,?_,?_⟩
  · intro x hit
    by_cases header : x = b
    · unfold Allocated bytes at region
      unfold bytes
      omega
    obtain ⟨row,j,live,field,rfl⟩ := (CodeFillBounds.member b _ x).mp (location x hit header)
    obtain ⟨align,lower,upper,_⟩ := FillHeap.address region (Nat.lt_of_lt_of_le live room) field
    exact ⟨align,by omega,by unfold addr; omega,upper,Nat.le_trans upper region.2.2,by omega⟩
  · intro x ne cap far
    rw [produce,untouched _ _ x (fun hit => far (location x hit ne))]
    simp [FillHeap.init,FillHeap.store,cap,ne]

theorem independent {a : Nat} {m' : Heap} (left : Represents b m ws)
    (right : Represents a m' ws) :
    m b = m' a ∧ m (b+8) = m' (a+8) ∧
      ∀ i, i < ws.length → (reads b i).map m = (reads a i).map m' :=
  ⟨left.count.trans right.count.symm,left.capacity.trans right.capacity.symm,
    fun _ live => (typed left live).trans (typed right live).symm⟩

end SoraSwap.CodePlanHeap

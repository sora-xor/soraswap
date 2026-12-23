/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammIndexed

/-!
Recover the scheduler pick for each principal operation in a prepared
TWAMM tick. A skipped order increments its skip counter. A fill resets
the counter and emits exactly the four transfers of the answered route.
The schedule comes from the opening book, before any slots are freed.
-/
namespace SoraSwap.TwammControl
open TwammTick.Projection (Book Pick batch due sized skipped)
open TwammIndexed (Manager State)
open TwammOnline (Gate Plan Prices Write opening walk price limit route setPrice)
open TwammReplay (Host transfers)
open TwammPool (size filled)
open SwapHistory (swapped)

variable {n : Nat} {c : Manager n}

def expand : List Pick → List Write → List Pick
  | k :: ks, w :: ws =>
    if w.2.skips = 0 then [k,k,k,k] ++ expand ks ws else expand ks ws
  | _, _ => []

def picks (s : State c) (now : Nat) (p : Plan n) :=
  expand (batch (opening c.host s.scan now) now) p.writes

def ids (s : State c) (now : Nat) (p : Plan n) := (picks s now p).map Pick.id
def slots (s : State c) (now : Nat) (p : Plan n) := (picks s now p).map Pick.slot

/-- Record the actual gate and quote at the provisional pool for each
    fill. A price miss updates the quote history but leaves that pool
    unchanged. Neither a missed quote nor an idle visit emits a leg. -/
inductive Trace (h : Host n) (allow : Gate n) (b : Book) (now : Nat) (side : Nat → Bool) :
    SwapHistory.State n → Prices → List Pick → List Write → List (Ledger.Op n) → Prop
  | done {a q} : Trace h allow b now side a q [] [] []
  | idle {a q k ks ws ops} (skip : (!sized b k.id || decide (due b < now)) = true)
      (rest : Trace h allow b now side a q ks ws ops) :
      Trace h allow b now side a q (k :: ks) ((k.id,skipped b now k.id) :: ws) ops
  | miss {a q k ks ws ops pool v}
      (active : ¬ (!sized b k.id || decide (due b < now)) = true)
      (quote : price h a (side k.id) (size b k) = some (pool,v)) (low : v < limit b k)
      (rest : Trace h allow b now side a (setPrice q k.id v) ks ws ops) :
      Trace h allow b now side a q (k :: ks)
        ((k.id,skipped {b with quoted := setPrice q k.id v} now k.id) :: ws) ops
  | fill {a q k ks ws ops pool v}
      (active : ¬ (!sized b k.id || decide (due b < now)) = true)
      (quote : price h a (side k.id) (size b k) = some (pool,v)) (enough : limit b k ≤ v)
      (permitted : allow a (route b side k) = true)
      (rest : Trace h allow b now side (swapped a pool (size b k) a.ledger)
        (setPrice q k.id v) ks ws ops) :
      Trace h allow b now side a q (k :: ks)
        ((k.id,filled pool (b.order k.id) (b.state k.id) now v) :: ws)
        (transfers h (side k.id) (size b k) v ++ ops)

variable {h : Host n} {allow : Gate n} {b : Book} {now : Nat} {side : Nat → Bool}
  {a : SwapHistory.State n} {q : Prices} {ks : List Pick} {ws : List Write}
  {ops : List (Ledger.Op n)} {p : Plan n} {s : State c} {i : Nat} {op : Ledger.Op n}

theorem walked (ok : walk h allow b now side a q ks = .ready p) :
    Trace h allow b now side a q ks p.writes p.ops := by
  induction ks generalizing a q p with
  | nil => simp [walk] at ok; subst p; exact .done
  | cons k ks ih =>
    simp only [walk] at ok
    split at ok
    · rename_i skip
      obtain ⟨_,step,rfl⟩ := TwammOnline.extended ok
      exact .idle skip (ih step)
    rename_i active
    split at ok
    · contradiction
    rename_i pool v quote
    split at ok
    · rename_i low
      obtain ⟨_,step,rfl⟩ := TwammOnline.extended ok
      exact .miss active quote low (ih step)
    rename_i enough
    split at ok
    · rename_i allowed
      obtain ⟨_,step,rfl⟩ := TwammOnline.extended ok
      exact .fill active quote (Nat.le_of_not_gt enough) allowed (ih step)
    contradiction

theorem prepared (ok : TwammIndexed.prepare s now = .ready p) :
    let b := opening c.host s.scan now
    Trace c.host c.allow b now s.side s.pool b.quoted (batch b now) p.writes p.ops := by
  obtain ⟨t,step,rfl,_⟩ := TwammOnline.prepared ok
  exact walked (p := t) step

theorem Trace.length (tr : Trace h allow b now side a q ks ws ops) :
    (expand ks ws).length = ops.length := by
  induction tr with
  | done => rfl
  | idle _ _ ih | miss _ _ _ _ ih => simpa [expand,skipped] using ih
  | fill _ _ _ _ _ ih => simp [expand,filled,transfers,Flows.route,ih]

theorem length (ok : TwammIndexed.prepare s now = .ready p) :
    (picks s now p).length = p.ops.length :=
  (prepared ok).length

theorem ids_length (ok : TwammIndexed.prepare s now = .ready p) :
    (ids s now p).length = p.ops.length := by rw [ids,List.length_map,length ok]

theorem slots_length (ok : TwammIndexed.prepare s now = .ready p) :
    (slots s now p).length = p.ops.length := by rw [slots,List.length_map,length ok]

def Filled (h : Host n) (allow : Gate n) (b : Book) (now : Nat) (side : Nat → Bool)
    (k : Pick) (w : Write) (leg : Nat) (op : Ledger.Op n) :=
  ∃ a pool paid, sized b k.id = true ∧ now ≤ due b ∧
    price h a (side k.id) (size b k) = some (pool,paid) ∧ limit b k ≤ paid ∧
    allow a (route b side k) = true ∧
    w = (k.id,filled pool (b.order k.id) (b.state k.id) now paid) ∧
    (transfers h (side k.id) (size b k) paid)[leg]? = some op

theorem Trace.atIndex (tr : Trace h allow b now side a q ks ws ops)
    (hit : ops[i]? = some op) :
    ∃ k ∈ ks, (expand ks ws)[i]? = some k ∧
      ∃ w ∈ ws, Filled h allow b now side k w (i % 4) op := by
  induction tr generalizing i with
  | done => simp at hit
  | idle _ _ ih | miss _ _ _ _ ih =>
    obtain ⟨k,mem,atK,w,written,ok⟩ := ih hit
    exact ⟨k,List.mem_cons_of_mem _ mem,by simpa [expand,skipped] using atK,
      w,List.mem_cons_of_mem _ written,ok⟩
  | @fill a q k ks ws ops pool v active quote enough permitted _ ih =>
    have four : (transfers h (side k.id) (size b k) v).length = 4 := rfl
    have row : expand (k :: ks) ((k.id,filled pool (b.order k.id) (b.state k.id) now v) :: ws) =
        [k,k,k,k] ++ expand ks ws := by simp [expand,filled]
    rw [row]
    by_cases small : i < 4
    · rw [List.getElem?_append_left (four.symm ▸ small)] at hit
      obtain ⟨fit,time⟩ : sized b k.id = true ∧ now ≤ due b := by simpa using active
      refine ⟨k,List.mem_cons_self,?_,_,List.mem_cons_self,
        a,pool,v,fit,time,quote,enough,permitted,rfl,?_⟩
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> rfl
      · rw [Nat.mod_eq_of_lt small]; exact hit
    · rw [List.getElem?_append_right (by omega),four] at hit
      obtain ⟨j,mem,atK,w,written,ok⟩ := ih hit
      rw [List.getElem?_append_right (by simp; omega)]
      rw [show (i - 4) % 4 = i % 4 by omega] at ok
      exact ⟨j,List.mem_cons_of_mem _ mem,atK,w,List.mem_cons_of_mem _ written,ok⟩

theorem atIndex (ok : TwammIndexed.prepare s now = .ready p) (hit : p.ops[i]? = some op) :
    let b := opening c.host s.scan now
    ∃ k ∈ batch b now, (picks s now p)[i]? = some k ∧
      (ids s now p)[i]? = some k.id ∧ (slots s now p)[i]? = some k.slot ∧
      1 ≤ k.slot ∧ k.slot ≤ 64 ∧ TwammSlots.Projection.lookup s.slots k.slot = some k.id ∧
      ∃ w ∈ p.writes, Filled c.host c.allow b now s.side k w (i % 4) op := by
  let b := opening c.host s.scan now
  obtain ⟨k,mem,atK,fill⟩ := (prepared ok).atIndex hit
  have loc : (picks s now p)[i]? = some k := atK
  have schedule := TwammTick.bounded b now
  have slot := schedule.ordered.subset (List.mem_map_of_mem (f := Pick.slot) mem)
  obtain ⟨offset,_,eq⟩ := List.mem_map.mp slot
  refine ⟨k,mem,loc,by rw [ids,List.getElem?_map,loc]; rfl,
    by rw [slots,List.getElem?_map,loc]; rfl,?_,?_,(schedule.eligible _ mem).1,fill⟩
  · rw [← eq]; omega
  · rw [← eq]; omega

/-- The occupied slot belongs to this live order in the pre-tick table,
    even if executing its final slice releases the slot. -/
theorem registered (init : TwammIndexed.Ready c s)
    (ok : TwammIndexed.prepare s now = .ready p) (hit : p.ops[i]? = some op) :
    ∃ id ∈ s.ids, (ids s now p)[i]? = some id ∧
      (slots s now p)[i]? = some (s.slots.slot id) ∧ s.slots.status id = 1 ∧
      s.slots.occupied (s.slots.slot id) = true ∧ s.slots.bySlot (s.slots.slot id) = some id := by
  obtain ⟨k,_,_,id,slot,_,_,used,_⟩ := atIndex ok hit
  obtain ⟨_,occupied,stored,live,back,_⟩ := init.valid.found used
  exact ⟨k.id,init.known live,id,by rw [back,slot],live,by rw [back,occupied],by rw [back,stored]⟩

/-- A skipped order after the wrap from slot 64 contributes no legs.
    The next fill starts at index four, independently of its slot. -/
theorem skipBetween :
    let done : Twamm.State := ⟨0,1,1,0,2,0,false,.finished,0,1,0⟩
    let idle : Twamm.State := ⟨1,0,0,0,1,1,false,.live,0,0,0⟩
    let labels := expand [⟨64,8⟩,⟨1,9⟩,⟨2,7⟩] [(8,done),(9,idle),(7,done)]
    labels.map Pick.id = [8,8,8,8,7,7,7,7] ∧
      labels.map Pick.slot = [64,64,64,64,2,2,2,2] :=
  ⟨rfl,rfl⟩

end SoraSwap.TwammControl

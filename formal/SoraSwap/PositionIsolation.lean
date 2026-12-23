/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LiquidityHistory

/-!
Frame properties for a particular LP position in both asset books. Position
IDs and owners use LiquidityHistory's fixed mapping from physical bin and
slot counted from the end of the list. Entitlement means fees including the
unrounded fraction at BinFees.scale, independently of the value of reserves.
-/
namespace SoraSwap.PositionIsolation

open BinFees (Position due payout)
open Liquidity (Side Request Terms)
open Liquidity.Projection (deposit remove claim withdraw collectPair)
open LiquidityHistory (Config Row History Deposit lookup select fresh posted)
open SwapHistory (Market State)

variable {n : Nat} {cfg : Config n} {m venue : Market n} {a s t z : State n}
  {k j : Int} {i : Nat} {d : Bool} {p : Position} {b q : Side}

structure Write (n : Nat) where
  key : Int
  slot : Nat
  actor : Fin n

/-- The position writes of a segment, in order. Allocation prepends a new
    zero row and never targets an old position. We keep every collection
    attempt, even if nothing is paid. Ledger and cache guards are dropped
    where they do not affect which positions may be written. -/
inductive Trace (cfg : Config n) (start : State n) : State n → List (Write n) → Prop where
  | first : Trace cfg start start []
  | allocate {a ws} (key : Int) (prior : Trace cfg start a ws) :
      Trace cfg start (fresh a key) ws
  | deposit {m a ws c} {r : Request} {b q : Side} {owner : Fin n} {launch : Bool}
      (terms : Terms) (after : Ledger.State n) (prior : Trace cfg start a ws)
      (row : Row m a r.bin b q) (call : Deposit cfg a c b.right.length r owner launch) :
      Trace cfg start (posted a r.bin (deposit b r.base terms.fb terms.minted).bin
        (deposit q r.quote terms.fq terms.minted).bin c after)
        (ws ++ [⟨r.bin,b.right.length,owner⟩])
  | redeem {m a ws key} {b q : Side} {owner : Fin n} {shares : Nat} {x y : Side × Nat}
      (c : BinCache.Pool) (after : Ledger.State n) (prior : Trace cfg start a ws)
      (row : Row m a key b q) (caller : cfg.owner key b.right.length = owner)
      (ok : withdraw b q shares cfg.baseTick cfg.quoteTick = some (x,y)) :
      Trace cfg start (posted a key x.1.bin y.1.bin c after)
        (ws ++ [⟨key,b.right.length,owner⟩])
  | collect {m a ws key} {b q : Side} {owner : Fin n} {x y : Side × Nat}
      (after : Ledger.State n) (prior : Trace cfg start a ws)
      (row : Row m a key b q) (caller : cfg.owner key b.right.length = owner)
      (ok : collectPair b q cfg.baseTick cfg.quoteTick = (x,y)) :
      Trace cfg start (posted a key x.1.bin y.1.bin a.cache after)
        (ws ++ [⟨key,b.right.length,owner⟩])
  | swaps {m a z ws} (prior : Trace cfg start a ws) (ops : SwapHistory.History m a z) :
      Trace cfg start z ws

variable {ws tail : List (Write n)}

/-- Every successful mixed history has a trace with exactly these forms. -/
theorem project (h : History cfg venue m z) :
    ∃ c ws, BinCache.Projection.init cfg.initial cfg.step = some c ∧
      Trace cfg (LiquidityHistory.empty venue c) z ws := by
  induction h with
  | init _ init _ => exact ⟨_,[],init,.first⟩
  | allocate _ _ _ ih =>
    obtain ⟨s,ws,base,prior⟩ := ih
    exact ⟨s,ws,base,.allocate _ prior⟩
  | deposit _ row call _ _ _ _ ih =>
    obtain ⟨s,_,base,prior⟩ := ih
    exact ⟨s,_,base,.deposit _ _ prior row call⟩
  | redeem _ row caller _ ok _ _ ih =>
    obtain ⟨s,_,base,prior⟩ := ih
    exact ⟨s,_,base,.redeem _ _ prior row caller ok⟩
  | claim _ row caller ok _ _ ih =>
    obtain ⟨s,_,base,prior⟩ := ih
    exact ⟨s,_,base,.collect _ prior row caller ok⟩
  | swaps _ ops ih =>
    obtain ⟨s,ws,base,prior⟩ := ih
    exact ⟨s,ws,base,.swaps prior ops⟩

theorem append (prefixTrace : Trace cfg s t ws) (later : Trace cfg t z tail) :
    Trace cfg s z (ws ++ tail) := by
  induction later with
  | first => simpa using prefixTrace
  | allocate key _ ih => exact .allocate key ih
  | deposit terms after _ row call ih =>
    rw [← List.append_assoc]
    exact .deposit terms after ih row call
  | redeem c after _ row caller ok ih =>
    rw [← List.append_assoc]
    exact .redeem c after ih row caller ok
  | collect after _ row caller ok ih =>
    rw [← List.append_assoc]
    exact .collect after ih row caller ok
  | swaps _ ops ih => exact .swaps ih ops

theorem actors (trace : Trace cfg s z ws) :
    ∀ w ∈ ws, cfg.owner w.key w.slot = w.actor := by
  induction trace with
  | first => simp
  | allocate _ _ ih | swaps _ _ ih => exact ih
  | deposit _ _ _ _ call ih =>
    simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro ih call.caller
  | redeem _ _ _ _ caller _ ih | collect _ _ _ caller _ ih =>
    simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro ih caller

def Untouched (ws : List (Write n)) (k : Int) (i : Nat) : Prop :=
  ∀ w ∈ ws, w.key = k → w.slot ≠ i

theorem other_owners (trace : Trace cfg s z ws)
    (others : cfg.owner k i ∉ ws.map Write.actor) : Untouched ws k i := by
  intro w mem key slot
  apply others
  rw [← key, ← slot, actors trace w mem]
  exact List.mem_map_of_mem mem

private theorem growth_write (direction d : Bool) (w : SwapExecution.Write) (xs : SwapFees.Sides) :
    (xs d).growth ≤ (SwapFees.Allocation.write direction w xs d).growth ∧
    (SwapFees.Allocation.write direction w xs d).positions = (xs d).positions := by
  cases direction <;> cases d <;> simp [SwapFees.Allocation.write,SwapFees.credit_eq]

private theorem replay (direction d : Bool) (k : Int) (writes : List SwapExecution.Write)
    (xs : SwapFees.Sides) :
    (xs d).growth ≤ (SwapFees.replay direction k writes xs d).growth ∧
    (SwapFees.replay direction k writes xs d).positions = (xs d).positions := by
  induction writes generalizing xs with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons w _ ih =>
    rw [SwapFees.replay]
    split
    · have next := growth_write direction d w xs
      have later := ih (SwapFees.Allocation.write direction w xs)
      exact ⟨Nat.le_trans next.1 later.1,later.2.trans next.2⟩
    · exact ih xs

/-- Even if the direction changes between swaps and the input side changes
    with it, each fee accumulator is monotone at the original physical key. -/
theorem swap_growth (ops : SwapHistory.History m a z) (k : Int) (d : Bool) :
    (a.inventory k d).growth ≤ (z.inventory k d).growth ∧
    (z.inventory k d).positions = (a.inventory k d).positions := by
  induction ops with
  | first => exact ⟨Nat.le_refl _,rfl⟩
  | outside _ _ _ _ _ ih | move _ _ ih => exact ih
  | @swap t pool amount _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    let dir := pool.cfg.baseInput
    let j := BinCache.orient dir k
    have rev : BinCache.orient dir j = k := by cases h : dir <;> simp [j,BinCache.orient,h]
    have step := replay dir d j (SwapExecution.posted pool amount) (t.inventory k)
    have atKey : SwapHistory.updated pool amount t.inventory k =
        SwapFees.replay dir j (SwapExecution.posted pool amount) (t.inventory k) := by
      change SwapFees.replay dir j _ (t.inventory (BinCache.orient dir j)) = _
      rw [rev]
    simp only [SwapHistory.swapped, atKey]
    exact ⟨Nat.le_trans ih.1 step.1, step.2.trans ih.2⟩

private theorem other_slot {x y : Side}
    (left : y.left = x.left) (right : y.right = x.right) (different : x.right.length ≠ i) :
    y.bin.positions.reverse[i]? = x.bin.positions.reverse[i]? := by
  simp only [Side.bin, left, right, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.cons_append, List.nil_append]
  by_cases early : i < x.right.reverse.length
  · rw [List.getElem?_append_left early,List.getElem?_append_left early]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt early),
      List.getElem?_append_right (Nat.le_of_not_lt early)]
    rw [List.length_reverse] at early ⊢
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero
      (show i - x.right.length ≠ 0 by omega)
    rw [eq]
    rfl

/-- The entire checkpoint, including shares, debt and unpaid whole units,
    remains the same away from the selected slot. -/
structure Frame (a z : State n) (k : Int) (i : Nat) (d : Bool) : Prop where
  growth : (a.inventory k d).growth ≤ (z.inventory k d).growth
  slot : ∀ p, lookup a k d i = some p → lookup z k d i = some p
  source : ∀ p, lookup z k d i = some p → p ≠ ⟨0,0,0⟩ → lookup a k d i = some p

theorem Frame.trans (first : Frame a t k i d) (next : Frame t z k i d) : Frame a z k i d :=
  ⟨Nat.le_trans first.growth next.growth, fun _ h => next.slot _ (first.slot _ h),
    fun p h nonzero => first.source _ (next.source p h nonzero) nonzero⟩

private theorem stable (growth : (a.inventory k d).growth ≤ (z.inventory k d).growth)
    (eq : lookup z k d i = lookup a k d i) : Frame a z k i d :=
  ⟨growth, fun _ h => eq.trans h,fun _ h _ => eq.symm.trans h⟩

private theorem original (found : lookup (fresh a j) k d i = some p) (nz : p ≠ ⟨0,0,0⟩) :
    lookup a k d i = some p := by
  by_cases same : k = j
  · subst j
    have eq : lookup (fresh a k) k d i =
        ((a.inventory k d).positions.reverse ++ [⟨0,0,0⟩])[i]? := by
      cases d <;> simp [lookup,fresh,posted,LiquidityHistory.store,LiquidityHistory.register]
    rw [eq] at found
    by_cases inOld : i < (a.inventory k d).positions.reverse.length
    · rwa [List.getElem?_append_left inOld] at found
    · rw [List.getElem?_append_right (Nat.le_of_not_lt inOld)] at found
      have member := List.mem_of_getElem? found
      exact False.elim (nz (List.mem_singleton.mp member))
  · simpa [lookup,fresh,posted,LiquidityHistory.store,same] using found

private structure Changed (x y : Side) : Prop where
  left : y.left = x.left
  right : y.right = x.right
  growth : x.growth ≤ y.growth

private theorem post {x y : Side} {after : Ledger.State n} {c : BinCache.Pool}
    (row : Row m a j b q) (different : j = k → b.right.length ≠ i)
    (base : Changed b x) (quote : Changed q y) :
    Frame a (posted a j x.bin y.bin c after) k i d := by
  by_cases same : j = k
  · subst j
    have other := different rfl
    have baseEq := other_slot base.left base.right other
    have quoteEq := other_slot quote.left quote.right (row.slot ▸ other)
    cases d
    · apply stable
      · simpa [posted,LiquidityHistory.store,row.quote,Side.bin] using quote.growth
      · simp [lookup, posted,LiquidityHistory.store,row.quote,quoteEq]
    · apply stable
      · simpa [posted,LiquidityHistory.store,row.base,Side.bin] using base.growth
      · simp [lookup, posted,LiquidityHistory.store,row.base,baseEq]
  · apply stable <;> simp [lookup,posted,LiquidityHistory.store,Ne.symm same]

private theorem split {w : Write n} (h : Untouched (ws ++ [w]) k i) :
    Untouched ws k i ∧ (w.key = k → w.slot ≠ i) := by
  simpa only [Untouched,List.forall_mem_append,List.forall_mem_singleton] using h

theorem frame (trace : Trace cfg a z ws) (quiet : Untouched ws k i) (d : Bool) :
    Frame a z k i d := by
  induction trace with
  | first => exact stable (Nat.le_refl _) rfl
  | allocate j _ ih =>
    apply (ih quiet).trans
    refine ⟨?_, fun _ h => LiquidityHistory.fresh_preserves h, fun _ => original⟩
    cases d <;> by_cases eq : k = j <;>
      simp [fresh,posted,LiquidityHistory.store,LiquidityHistory.register,eq]
  | swaps _ ops ih =>
    obtain ⟨growth,same⟩ := swap_growth ops k d
    exact (ih quiet).trans (stable growth (by simp [lookup,same]))
  | deposit _ _ _ row _ ih =>
    obtain ⟨rest,other⟩ := split quiet
    exact (ih rest).trans (post row other ⟨rfl,rfl,Nat.le_add_right _ _⟩
      ⟨rfl,rfl,Nat.le_add_right _ _⟩)
  | redeem _ _ _ row _ ok ih =>
    obtain ⟨rest,other⟩ := split quiet
    unfold withdraw at ok
    dsimp only at ok
    split at ok
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact (ih rest).trans (post row other ⟨rfl,rfl,Nat.le_refl _⟩ ⟨rfl,rfl,Nat.le_refl _⟩)
    · contradiction
  | collect _ _ row _ ok ih =>
    obtain ⟨rest,other⟩ := split quiet
    unfold collectPair at ok
    dsimp only at ok
    split at ok <;>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok <;>
      exact (ih rest).trans (post row other ⟨rfl,rfl,Nat.le_refl _⟩ ⟨rfl,rfl,Nat.le_refl _⟩)

private theorem due_le {old new : Nat} (p : Position) (le : old ≤ new) :
    due old p ≤ due new p := by
  unfold due
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le _)) _

private theorem payout_le {old new : Nat} (p : Position) (le : old ≤ new) (tick : Nat) :
    payout old tick p ≤ payout new tick p := by
  unfold payout Pricing.down
  apply Nat.mul_le_mul_right
  apply Nat.div_le_div_right
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le _)

/-- After other owners' calls, an existing checkpoint keeps all fields.
    Both fractional fees and immediately payable fees are nondecreasing at
    any fixed precision. A retired zero-share row acquires no new fees. -/
theorem isolated (trace : Trace cfg a z ws) (others : cfg.owner k i ∉ ws.map Write.actor)
    (present : lookup a k d i = some p) :
    let g := (a.inventory k d).growth
    let h := (z.inventory k d).growth
    lookup z k d i = some p ∧ g ≤ h ∧ due g p ≤ due h p ∧
    (∀ tick, payout g tick p ≤ payout h tick p) ∧
    (p.shares = 0 → due h p = due g p) := by
  have protectedSlot := frame trace (other_owners trace others) d
  exact ⟨protectedSlot.slot _ present, protectedSlot.growth, due_le p protectedSlot.growth,
    payout_le p protectedSlot.growth, fun retired => by simp [due,retired]⟩

/-- Exact entitlement change in scaled units. Reachability discharges
    the debt bound at the beginning of the segment. -/
theorem accrual (prior : History cfg venue m a) (key : k ∈ m.keys)
    (trace : Trace cfg a z ws) (quiet : Untouched ws k i)
    (present : lookup a k d i = some p) :
    let g := (a.inventory k d).growth
    let h := (z.inventory k d).growth
    due h p = due g p + p.shares * (h - g) := by
  have safe := (LiquidityHistory.preserved prior).sound
  have valid : BinLedger.Valid (a.inventory k d) :=
    (BinLedger.custody (safe.accounts d)).1 _
      (List.mem_map_of_mem (f := fun k => a.inventory k d) key)
  have mem : p ∈ (a.inventory k d).positions :=
    List.mem_reverse.mp (List.mem_of_getElem? present)
  have bound := SwapFees.debt_bound valid.covered p mem
  have increase := (frame trace quiet d).growth
  simp only [due]
  rw [← Nat.sub_add_sub_cancel increase bound, Nat.mul_add]
  omega

/-- One owner and slot identifies both checkpoints. This remains true
    across changes to the live index, cursor, order direction or other
    providers' holdings. The exact increment is measured before rounding. -/
theorem both (prior : History cfg venue m a) (row : Row m a k b q)
    (trace : Trace cfg a z ws) (others : cfg.owner k b.right.length ∉ ws.map Write.actor) :
    let slot := b.right.length
    let gb := (z.inventory k true).growth
    let gq := (z.inventory k false).growth
    lookup z k true slot = some b.current ∧ lookup z k false slot = some q.current ∧
    b.current.shares = q.current.shares ∧
    due gb b.current = due b.growth b.current + b.current.shares * (gb - b.growth) ∧
    due gq q.current = due q.growth q.current + q.current.shares * (gq - q.growth) ∧
    payout b.growth cfg.baseTick b.current ≤ payout gb cfg.baseTick b.current ∧
    payout q.growth cfg.quoteTick q.current ≤ payout gq cfg.quoteTick q.current := by
  have quiet := other_owners trace others
  obtain ⟨base,quote⟩ := select row
  have left := isolated trace others base
  have right := isolated trace others quote
  have gain := accrual prior row.key trace quiet base
  have earn := accrual prior row.key trace quiet quote
  have paired := LiquidityHistory.consistent (LiquidityHistory.preserved prior).sound row
  simp only [row.base,row.quote,Liquidity.Side.bin] at gain earn left right
  exact ⟨left.1,right.1,paired.position,gain,earn,left.2.2.2.1 _,right.2.2.2.1 _⟩

/-- A dormant position holds no shares. Reusing the bin can neither take
    its credit nor allocate it a share of another LP's new fees. -/
theorem retired (prior : History cfg venue m a) (row : Row m a k b q)
    (dormant : k ∉ m.live) (trace : Trace cfg a z ws)
    (others : cfg.owner k b.right.length ∉ ws.map Write.actor) :
    lookup z k true b.right.length = some b.current ∧
    lookup z k false b.right.length = some q.current ∧
    due (z.inventory k true).growth b.current = due b.growth b.current ∧
    due (z.inventory k false).growth q.current = due q.growth q.current := by
  have safe := (LiquidityHistory.preserved prior).sound
  have zero := mt (safe.indexed k row.key).mpr dormant
  rw [row.base] at zero
  change ¬0 < b.total at zero
  have issued := (LiquidityHistory.consistent safe row).baseValid.issued
  simp [Liquidity.Side.bin, BinFees.supply] at issued
  have small : b.current.shares = 0 := by omega
  obtain ⟨left,right,shares,gain,earn,_⟩ := both prior row trace others
  exact ⟨left,right,by simpa [small] using gain, by simpa [← shares, small] using earn⟩

/-- If an existing checkpoint is overwritten, disappears, or loses any
    fractional entitlement, a call by its owner targeted this exact slot.
    A call by that owner against a different slot cannot suffice. -/
theorem owner_required (trace : Trace cfg a z ws) (present : lookup a k d i = some p)
    (change : lookup z k d i ≠ some p ∨
      due (z.inventory k d).growth p < due (a.inventory k d).growth p) :
    ∃ w ∈ ws, w.key = k ∧ w.slot = i ∧ w.actor = cfg.owner k i := by
  by_cases quiet : Untouched ws k i
  · have fixed := frame trace quiet d
    exact False.elim (change.elim (fun lost => lost (fixed.slot _ present))
      (Nat.not_lt_of_le (due_le p fixed.growth)))
  · apply Classical.byContradiction
    intro no
    apply quiet
    intro w mem key slot
    exact no ⟨w,mem,key,slot,by rw [← actors trace w mem, key, slot]⟩

/-- A whole-history statement with one common trace for every bin and
    both assets. Each non-default checkpoint has an owner-authorized write
    to that exact slot, even when the bin no longer has a cached price. -/
theorem provenance (history : History cfg venue m z) :
    ∃ c ws, BinCache.Projection.init cfg.initial cfg.step = some c ∧
      Trace cfg (LiquidityHistory.empty venue c) z ws ∧
      ∀ k d i p, lookup z k d i = some p → p ≠ ⟨0,0,0⟩ →
        ∃ w ∈ ws, w.key = k ∧ w.slot = i ∧ w.actor = cfg.owner k i := by
  obtain ⟨c,ws,init,trace⟩ := project history
  refine ⟨c,ws,init,trace,?_⟩
  intro key side index checkpoint present nz
  apply Classical.byContradiction
  intro no
  have untouched : Untouched ws key index := by
    intro w mem eq slot
    exact no ⟨w,mem,eq,slot,by rw [← actors trace w mem,eq,slot]⟩
  have impossible := (frame trace untouched side).source checkpoint present nz
  simp [lookup,LiquidityHistory.empty,BinLedger.empty] at impossible

end SoraSwap.PositionIsolation

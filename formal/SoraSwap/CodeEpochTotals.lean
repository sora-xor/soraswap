/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochHelpers
import SoraSwap.CodeEpochLoops
import SoraSwap.AuctionResume

/-! The decoded `totals_at_tick` computes `AuctionResume.Projection.totals`
on every stored book, including its error for an unreadable index. -/
namespace SoraSwap.CodeEpochTotals
open CodeEpochMachine CodeEpochExec CodeEpochHelpers CodeEpochLoops
open CodeEpochBlocks (known)
open CodeEpochNumeric (Value Scale digits)
open CodeEpochReplay (query)
open AuctionScan (Table)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (unit)
open AuctionTotals.Projection (Pair Totals)
open AuctionErrors.Projection (Cause Side nominal)
open AuctionResume.Projection (rows totals)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def code (c : Cause) : Nat := AuctionErrors.Projection.code (nominal c)

/-- One stored order, for a deposit counted in quanta of its own asset. An
absent field reads as zero, as in the contract. -/
structure Order (m : Memory) (t : Table) (codes : Nat → Nat) (base quote : Scale)
    (id : Nat) : Prop where
  status : (m.read (.order 18 id)).getD (.integer 0) = .integer (t.slot id).status
  epoch : (m.read (.order 9 id)).getD (.integer 0) = .integer ((t.storedEpoch id).getD 0)
  side : (m.read (.order 20 id)).getD (.integer 0) = .integer (codes id)
  limit : (m.read (.order 60 id)).getD (.integer 0) = .integer (t.slot id).limit
  amount : (m.read (.order 64 id)).getD (.qty 0) =
    .qty ((t.slot id).amount * unit (if codes id = 1 then quote else base))

/-- The rows of the open epoch in storage, as the source model names them. -/
structure Rows (m : Memory) (t : Table) (codes : Nat → Nat) (key stop : Nat)
    (base quote : Scale) : Prop where
  stop : m.read (.scalar 45) = some (.integer stop)
  epoch : m.read (.scalar 46) = some (.integer key)
  first : m.read (.row 47 key) = t.first.map Value.integer
  name : ∀ j, m.read (.row 73 j) = (t.name j).map Value.name
  order : ∀ j id, t.name j = some id → Order m t codes base quote id

def sides (codes : Nat → Nat) : Side := fun id => codes id

/-- The words which are live in a pass. -/
def live (e : Epoch) (first offset : Nat) (a : Pair) : List Value :=
  [.integer first,.integer offset,.integer e.tick,.integer (digits e.baseScale),
    .qty (AuctionSettlement.Projection.lot e * unit e.baseScale),
    .qty (a.2 * unit e.baseScale),.qty (a.1 * unit e.baseScale)]

def quantities (e : Epoch) (v : Totals) : List Value :=
  [.qty (v.bid * unit e.baseScale),.qty (v.ask * unit e.baseScale),
    .qty (v.volume * unit e.baseScale)]

/-- What a private call returns when the model returns this. -/
def reply {α : Type} (m : Memory) (f : α → List Value) : Except Cause α → Outcome
  | .error c => .error (code c)
  | .ok v => .ok (f v,m)

theorem range7 : List.range 7 = [0,1,2,3,4,5,6] := rfl

variable {now d key stop : Nat} {m : Memory} {t : Table} {codes : Nat → Nat} {e : Epoch}

theorem least (b x y : Nat) : (if x * b ≤ y * b then x * b else y * b) = min x y * b := by
  by_cases h : x ≤ y
  · rw [ite_eq_left (Nat.mul_le_mul_right b h),Nat.min_eq_left h]
  · by_cases z : b = 0
    · simp [z]
    · have : ¬x * b ≤ y * b := fun h' => h (Nat.le_of_mul_le_mul_right h' (Nat.pos_of_ne_zero z))
      rw [ite_eq_right this,Nat.min_eq_right (Nat.le_of_not_le h)]

/-- Evaluate one pass of the loop on its live words. -/
macro "pass" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| evaluate [loaded,live,fresh,range7,rowLog,rowHost,rowStop,more,beyond,CodeEpochLoops.live,
    CodeEpochLoops.same,taken,onBid,CodeEpochLoops.least,index,nameKey,named,orZero,scalar,plus,
    CodeEpochNumeric.compare,CodeEpochNumeric.binary,literal2,literal6,literal55,$xs,*])

/-- The pass after the last row returns both sums and the smaller one. -/
theorem ended (book : Rows m t codes key stop e.baseScale e.quoteScale) {n first offset : Nat}
    {a : Pair} (done : offset ≥ 64 ∨ first + offset ≥ stop) :
    passes known now (exec known now d) .totals (n+1) (rowLoop.state 5695)
        (loaded (live e first offset a)) m =
      some (.ok (quantities e ⟨a.1,a.2,min a.1 a.2⟩,m)) := by
  have sum := least (unit e.baseScale) a.1 a.2
  obtain ⟨last,_,_,_,_⟩ := book
  simp only [quantities,← sum]
  by_cases full : offset ≥ 64
  · have : ¬offset < 64 := by omega
    refine CodeEpochExec.last (rowTrace .full true true
      (decide (a.1 * unit e.baseScale ≤ a.2 * unit e.baseScale))) rfl ?_
    by_cases fewer : a.1 * unit e.baseScale ≤ a.2 * unit e.baseScale <;> pass []
  · have : offset < 64 := by omega
    have : stop ≤ first + offset := by omega
    refine CodeEpochExec.last (rowTrace .past true true
      (decide (a.1 * unit e.baseScale ≤ a.2 * unit e.baseScale))) rfl ?_
    by_cases fewer : a.1 * unit e.baseScale ≤ a.2 * unit e.baseScale <;> pass []

theorem unnamed (book : Rows m t codes key stop e.baseScale e.quoteScale) {n first offset : Nat}
    {a : Pair} (more : offset < 64) (inside : first + offset < stop)
    (missing : t.name (first + offset) = none) :
    passes known now (exec known now d) .totals (n+1) (rowLoop.state 5695)
        (loaded (live e first offset a)) m = some (.error 28) := by
  have none_ := book.name (first + offset)
  obtain ⟨last,_,_,_,_⟩ := book
  have : ¬stop ≤ first + offset := by omega
  rw [missing] at none_
  refine CodeEpochExec.last (rowTrace .unnamed true true true) rfl ?_
  pass []

/-- An integer field is stored, or it is absent and reads as zero. -/
theorem field {p : Place} {n : Nat} (h : (m.read p).getD (.integer 0) = .integer n) :
    (m.read p = none ∧ n = 0) ∨ m.read p = some (.integer n) := by
  cases r : m.read p with
  | none => simp only [r,Option.getD_none,Value.integer.injEq] at h; exact .inl ⟨rfl,h.symm⟩
  | some v => simp only [r,Option.getD_some] at h; exact .inr (congrArg some h)

/-- What a readable row adds to the sums. -/
def counted (t : Table) (codes : Nat → Nat) (key : Nat) (e : Epoch) (id : Nat) (a : Pair) : Pair :=
  if (t.slot id).status = 1 ∧ (t.storedEpoch id).getD 0 = key then
    AuctionResume.Projection.add e (sides codes id) (t.slot id) a else a

theorem visited (book : Rows m t codes key stop e.baseScale e.quoteScale) (pos : 0 < e.tick)
    {n first offset id : Nat} {a : Pair} (more : offset < 64) (inside : first + offset < stop)
    (found : t.name (first + offset) = some id) :
    passes known now (exec known now (d+2)) .totals (n+1) (rowLoop.state 5695)
        (loaded (live e first offset a)) m =
      passes known now (exec known now (d+2)) .totals n (rowLoop.state 5695)
        (loaded (live e first (offset+1) (counted t codes key e id a))) m := by
  have order := book.order _ _ found
  have name := book.name (first + offset)
  obtain ⟨last,here,_,_,_⟩ := book
  have : ¬stop ≤ first + offset := by omega
  rw [found] at name
  simp only [Option.map_some] at name
  have crossed := crosses (now := now) (d := d+1) (m := m) (id := id) e.tick order.side order.limit
  obtain ⟨status,epoch,_,_,amount⟩ := order
  by_cases shut : (t.slot id).status ≠ 1
  · refine again (rowTrace .closed (m.read (.order 18 id)).isSome true true) rfl rfl ?_
    rcases field status with ⟨s,z⟩ | s <;> pass [counted]
  have open_ : (t.slot id).status = 1 := Decidable.not_not.mp shut
  have s := (field status).resolve_left (by omega)
  rw [open_] at s
  by_cases others : (t.storedEpoch id).getD 0 ≠ key
  · refine again (rowTrace .other (m.read (.order 18 id)).isSome
      (m.read (.order 9 id)).isSome true) rfl rfl ?_
    rcases field epoch with ⟨k,z⟩ | k
    · have unset : ¬0 = key := by rw [← z]; exact others
      pass [counted]
    · pass [counted]
  have ours : (t.storedEpoch id).getD 0 = key := Decidable.not_not.mp others
  rw [ours] at epoch
  have whole (bid : Bool) (coded : codes id = if bid then 1 else 2) := capacity (now := now) (d := d)
    (m := m) e {t.slot id with bid} pos (id := id) (by
      rw [amount]; cases bid <;> simp [coded,CodeEpochNumeric.deposit])
      (AuctionSettlement.Projection.lot e)
  by_cases bid : codes id = 1 ∧ (t.slot id).limit ≥ e.tick
  · have full : exec known now (d+2) .capacity [.name id,.integer 1,.integer e.tick,
        .integer (digits e.baseScale),
        .qty (AuctionSettlement.Projection.lot e * unit e.baseScale)] m =
        some (.ok ([.qty (AuctionSettlement.Projection.capacity e {t.slot id with bid := true} *
          unit e.baseScale)],m)) := whole true (by simp [bid.1])
    have accepted : side (codes id) (t.slot id).limit e.tick = 1 := by simp [side,bid]
    rw [accepted] at crossed
    refine again (rowTrace .bid (m.read (.order 18 id)).isSome
      (m.read (.order 9 id)).isSome true) rfl rfl ?_
    rcases field epoch with ⟨k,z⟩ | k <;> pass [counted,sides,AuctionResume.Projection.add,Nat.add_mul]
  by_cases ask : codes id = 2 ∧ (t.slot id).limit ≤ e.tick
  · have full : exec known now (d+2) .capacity [.name id,.integer 2,.integer e.tick,
        .integer (digits e.baseScale),
        .qty (AuctionSettlement.Projection.lot e * unit e.baseScale)] m =
        some (.ok ([.qty (AuctionSettlement.Projection.capacity e {t.slot id with bid := false} *
          unit e.baseScale)],m)) := whole false (by simp [ask.1])
    have accepted : side (codes id) (t.slot id).limit e.tick = 2 := by simp [side,ask]
    rw [accepted] at crossed
    refine again (rowTrace .ask (m.read (.order 18 id)).isSome
      (m.read (.order 9 id)).isSome true) rfl rfl ?_
    rcases field epoch with ⟨k,z⟩ | k <;> pass [counted,sides,AuctionResume.Projection.add,Nat.add_mul]
  · have declined : side (codes id) (t.slot id).limit e.tick = 0 := by simp [side,bid,ask]
    have same : counted t codes key e id a = a := by
      have b : ¬((codes id : Int) = 1 ∧ (t.slot id).limit ≥ e.tick) := by omega
      have k : ¬((codes id : Int) = 2 ∧ (t.slot id).limit ≤ e.tick) := by omega
      simp only [counted,open_,ours,and_self,ite_true,AuctionResume.Projection.add,sides]
      rw [ite_eq_right b,ite_eq_right k]
    rw [declined] at crossed
    rw [same]
    refine again (rowTrace .declined (m.read (.order 18 id)).isSome
      (m.read (.order 9 id)).isSome true) rfl rfl ?_
    rcases field epoch with ⟨k,z⟩ | k <;> pass []

/-- Every pass of the loop, from any row. The last bound is the number of
passes which the frame allows. -/
theorem looped (book : Rows m t codes key stop e.baseScale e.quoteScale) (pos : 0 < e.tick)
    {first : Nat} : ∀ (n offset : Nat) (a : Pair), offset + n = 64 →
    passes known now (exec known now (d+2)) .totals (n+1) (rowLoop.state 5695)
        (loaded (live e first offset a)) m =
      some (match rows t (sides codes) key stop e n (first + offset) a with
        | .error c => .error (code c)
        | .ok v => .ok (quantities e ⟨v.1,v.2,min v.1 v.2⟩,m))
  | 0,offset,a,size => ended book (.inl (by omega))
  | n+1,offset,a,size => by
    by_cases past : first + offset ≥ stop
    · rw [ended book (.inr past),rows,ite_eq_left past]
    rw [rows,ite_eq_right past]
    cases found : t.name (first + offset) with
    | none => exact unnamed book (by omega) (by omega) found
    | some id =>
      rw [visited book pos (by omega) (by omega) found,looped book pos n (offset+1) _ (by omega)]
      rfl

/-- The decoded frame returns the totals of the source model, or its error. -/
theorem totals_eq (book : Rows m t codes key stop e.baseScale e.quoteScale) (pos : 0 < e.tick) :
    exec known now (d+3) .totals [.integer e.tick,.integer (digits e.baseScale),
        .integer (digits e.quoteScale)] m =
      some (reply m (quantities e) (totals t (sides codes) key stop e)) := by
  have sized := lot (now := now) (d := d) (m := m) e pos
  have start := book.first
  have here := book.epoch
  cases first : t.first with
  | none =>
    rw [first] at start
    refine complete (openingTrace false) rfl ?_
    evaluate [opening,firstKey,scalar,totals,reply,code]
    rfl
  | some i =>
    rw [first] at start
    rw [entered rfl,again (vs := live e i 0 (0,0)) (k := m) (openingTrace true) rfl rfl (by
      evaluate [opening,firstKey,scalar,live,literal6,literal34])]
    rw [looped book pos 64 0 (0,0) rfl]
    simp only [totals,first,Nat.add_zero]
    cases rows t (sides codes) key stop e 64 i (0,0) <;> rfl

end SoraSwap.CodeEpochTotals

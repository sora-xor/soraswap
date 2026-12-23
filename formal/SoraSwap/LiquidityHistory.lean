/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Liquidity
import SoraSwap.SwapHistory
import SoraSwap.TwammHistory

/-!
LP operations and swaps use the same ledger and the same two bin books.
Fix a finite list of all physical keys touched by the history, including
retired keys. The live price cache is independent and may shrink and grow.
A fresh position adds a ghost zero row at the front of both books. Indexing
from the right preserves every earlier position's identity. We assume a
faithful mapping from contract IDs to these indices and owners, authentic
caller and launchpad bindings, faithful pool parameters, representable
arithmetic, and atomic, admitted ledger traces.
-/
namespace SoraSwap.LiquidityHistory

open Liquidity (Side Request Terms)
open Liquidity.Projection
open BinLedger (Bin Batch Edit)
open SwapHistory (State Market)
open BinFees (Position)
open SwapFees (Inventory)
open BinCache.Projection (ensure retire)

variable {n : Nat} {m : Market n} {a z : State n} {k : Int} {b q : Side}
  {c : BinCache.Pool} {after : Ledger.State n} {owner : Fin n}

structure Matches (b q : Bin) : Prop where
  total : b.total = q.total
  positions : b.positions.map Position.shares = q.positions.map Position.shares

structure Sound (m : Market n) (a : State n) : Prop extends SwapHistory.Sound m a where
  paired : ∀ k ∈ m.keys, Matches (a.inventory k true) (a.inventory k false)
  indexed : ∀ k ∈ m.keys, k ∈ m.live ↔ 0 < (a.inventory k true).total

structure Row (m : Market n) (a : State n) (k : Int) (b q : Side) : Prop where
  key : k ∈ m.keys
  base : a.inventory k true = b.bin
  quote : a.inventory k false = q.bin
  slot : b.right.length = q.right.length

private structure Same (b q : Side) : Prop where
  total : b.total = q.total
  left : b.left.map Position.shares = q.left.map Position.shares
  shares : b.current.shares = q.current.shares
  right : b.right.map Position.shares = q.right.map Position.shares

private theorem Same.matches (h : Same b q) : Matches b.bin q.bin := by
  refine ⟨h.total, ?_⟩
  simp [Side.bin, h.left, h.right, h.shares]

private theorem same (safe : Sound m a) (row : Row m a k b q) : Same b q := by
  have h := safe.paired k row.key
  rw [row.base, row.quote] at h
  have eq := h.positions
  simp only [Side.bin, List.map_append, List.map_cons] at eq
  have lens := congrArg List.length eq
  simp only [List.length_append, List.length_cons, List.length_map, row.slot] at lens
  have leftLen : (b.left.map Position.shares).length = (q.left.map Position.shares).length := by
    simp; omega
  obtain ⟨l,r⟩ := List.append_inj eq leftLen
  exact ⟨h.total, l, (List.cons.inj r).1, (List.cons.inj r).2⟩

/-- A successful dual lookup derives both validity witnesses and equality
    of the selected shares from the whole pool. -/
theorem consistent (safe : Sound m a) (row : Row m a k b q) : Liquidity.Consistent b q := by
  have valid (d : Bool) : BinLedger.Valid (a.inventory k d) :=
    (BinLedger.custody (safe.accounts d)).1 _
      (List.mem_map_of_mem (f := fun k => a.inventory k d) row.key)
  exact ⟨row.base ▸ valid true, row.quote ▸ valid false,
    (same safe row).total, (same safe row).shares⟩

/-- A single physical bin may receive a fee before minting any shares.
    A no-op collection can leave both checkpoints untouched. -/
private inductive Edits : Bin → Bin → Nat → Nat → Prop where
  | start (b : Bin) : Edits b b 0 0
  | next {b c d : Bin} {i o x y : Nat} :
      Edits b c i o → Edit c d x y → Edits b d (i+x) (o+y)

private theorem one {b c : Bin} {i o : Nat} (op : Edit b c i o) : Edits b c i o := by
  simpa using Edits.next (.start b) op

private theorem applyEdits {b c : Bin} {l r : List Bin} {i o : Nat} (e : Edits b c i o) :
    Batch (l ++ b :: r) (l ++ c :: r) i o := by
  induction e with
  | start => exact .start _
  | next _ op ih => exact .apply ih op

def store (s : Inventory) (k : Int) (b q : Bin) : Inventory :=
  fun j d => if j = k then if d then b else q else s j d

def posted (a : State n) (k : Int) (b q : Bin) (c : BinCache.Pool)
    (after : Ledger.State n) : State n := ⟨c, store a.inventory k b q, after⟩

private theorem batch {s : Inventory} {b q : Bin} {i o : Nat}
    (key : k ∈ m.keys) (d : Bool) (e : Edits (s k d) (if d then b else q) i o) :
    Batch (SwapHistory.book m.keys s d) (SwapHistory.book m.keys (store s k b q) d) i o := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem key
  have unique := m.unique
  rw [eq] at unique
  obtain ⟨_,right,apart⟩ := List.nodup_append.mp unique
  have fixed (xs : List Int) (absent : k ∉ xs) :
      (xs.map fun j => store s k b q j d) = xs.map fun j => s j d := by
    apply List.map_congr_left
    intro j mem
    exact ite_eq_right (fun e : j = k => absent (e ▸ mem))
  have left : k ∉ l := fun h => apart k h k List.mem_cons_self rfl
  simp only [SwapHistory.book, eq, List.map_append, List.map_cons, fixed l left,
    fixed r (List.nodup_cons.mp right).1]
  simp only [store, ite_true]
  exact applyEdits e

private def cash (m : Market n) (owner : Fin n) (ib iq ob oq : Nat) :=
  pair owner m.vault (m.asset true) (m.asset false) ib iq ++
  pair m.vault owner (m.asset true) (m.asset false) ob oq

private theorem selected (x y : Fin n) (b q : Nat) (d : Bool) :
    BinLedger.project (m.asset d) (pair x y (m.asset true) (m.asset false) b q) =
      BinLedger.leg (m.asset d) x y (if d then b else q) := by
  cases d <;> by_cases hb : b = 0 <;> by_cases hq : q = 0 <;>
    simp [BinLedger.project, BinLedger.leg, pair, AuctionSettlement.Projection.leg,
      hb, hq, Nat.pos_iff_ne_zero, m.distinct, m.distinct.symm]

private theorem paid {b q : Bin} {ib iq ob oq : Nat} (key : k ∈ m.keys)
    (old : SwapHistory.Sound m a) (outside : owner ≠ m.vault)
    (run : Ledger.run m.auth a.ledger (cash m owner ib iq ob oq) = some after)
    (base : Edits (a.inventory k true) b ib ob)
    (quote : Edits (a.inventory k false) q iq oq) (d : Bool) :
    BinLedger.History (m.asset d) m.vault m.auth m.initial
      (SwapHistory.book m.keys (store a.inventory k b q) d) after := by
  have edit : Edits (a.inventory k d) (if d then b else q)
      (if d then ib else iq) (if d then ob else oq) := by cases d <;> assumption
  refine .commit (old.accounts d) (batch key d edit) outside ?_ run
  unfold cash
  change BinLedger.project _ (_ ++ _) = _
  have distribute (l r : List (Ledger.Op n)) :
      BinLedger.project (m.asset d) (l ++ r) =
        BinLedger.project (m.asset d) l ++ BinLedger.project (m.asset d) r := List.filter_append l r
  rw [distribute, selected, selected]

/-- Update the live set only. A retired key remains in the custody book. -/
def reindex (m : Market n) (live : List Int) (incl : ∀ j ∈ live, j ∈ m.keys) : Market n :=
  {m with live, included := incl}

private theorem commit {b q : Bin} {ib iq ob oq : Nat} {ids : List Int}
    {incl : ∀ j ∈ ids, j ∈ m.keys}
    (old : Sound m a) (key : k ∈ m.keys)
    (index : BinCache.Sound c ids) (hit : k ∈ ids ↔ 0 < b.total)
    (other : ∀ j, j ≠ k → (j ∈ ids ↔ j ∈ m.live))
    (matched : Matches b q)
    (base : Edits (a.inventory k true) b ib ob)
    (quote : Edits (a.inventory k false) q iq oq)
    (outside : owner ≠ m.vault)
    (run : Ledger.run m.auth a.ledger (cash m owner ib iq ob oq) = some after) :
    Sound (reindex m ids incl) (posted a k b q c after) := by
  have all (j : Int) (h : j ∈ m.keys) :
      Matches (store a.inventory k b q j true) (store a.inventory k b q j false) := by
    by_cases eq : j = k
    · simpa [store, eq] using matched
    · simpa [store, eq] using old.paired j h
  refine ⟨⟨index, paid (m := m) (a := a) key old.toSound outside run base quote,
    fun j h => (all j (incl j h)).total⟩, all, ?_⟩
  intro j mem
  by_cases eq : j = k
  · simpa [reindex, posted, store, eq] using hit
  · simpa [reindex, posted, store, eq] using (other j eq).trans (old.indexed j mem)

private theorem mint {amount fee minted : Nat} (enough : fee ≤ amount)
    (initial : b.total = 0 → fee = 0) (pos : 0 < minted) :
    Edits b.bin (deposit b amount fee minted).bin amount 0 := by
  let mid : Bin := {b.bin with
    pot := b.pot + fee
    growth := b.growth + fee * BinFees.scale / b.total}
  have credited : Edits b.bin mid fee 0 := by
    by_cases live : 0 < b.total
    · exact one (.fee b.bin fee live)
    · have zero := initial (by omega)
      simpa [mid,zero,Side.bin] using Edits.start b.bin
  have increase := Edits.next credited (.add _ _ _ _ b.left b.current b.right (amount-fee) minted pos)
  rw [Nat.add_sub_of_le enough] at increase
  exact increase

def ensureKeys (m : Market n) (k : Int) (key : k ∈ m.keys) : Market n :=
  reindex m (if k ∈ m.live then m.live else k :: m.live) (by
    intro j hj
    split at hj
    · exact m.included j hj
    rcases List.mem_cons.mp hj with rfl|old
    · exact key
    exact m.included j old)

def retireKeys (m : Market n) (k : Int) : Market n :=
  reindex m (m.live.erase k) (fun j h => m.included j (List.mem_of_mem_erase h))

variable {r : Request} {t : Terms} {tb tq shares : Nat} {x y : Side × Nat}

theorem add (old : Sound m a) (row : Row m a r.bin b q)
    (ensureOk : ensure a.cache r.bin = some c)
    (rules : Liquidity.Market r) (ok : accept r b.reserve q.reserve b.total = some t)
    (outside : owner ≠ m.vault)
    (run : Ledger.run m.auth a.ledger
      (pair owner m.vault (m.asset true) (m.asset false) r.base r.quote) = some after) :
    Sound (ensureKeys m r.bin row.key)
      (posted a r.bin (deposit b r.base t.fb t.minted).bin
        (deposit q r.quote t.fq t.minted).bin c after) := by
  have h := same old row
  have admitted := Liquidity.admission ok
  obtain ⟨bl,ql,_,_,_,first,_⟩ := Liquidity.charges rules admitted
  have base := mint (b := b) bl (fun e => (first e).1) admitted.positive
  have quote := mint (b := q) ql (fun e => (first (h.total.trans e)).2.1) admitted.positive
  rw [← row.base] at base
  rw [← row.quote] at quote
  have matched : Same (deposit b r.base t.fb t.minted) (deposit q r.quote t.fq t.minted) :=
    ⟨congrArg (fun n => n + t.minted) h.total, h.left,
      congrArg (fun n => n + t.minted) h.shares,h.right⟩
  refine commit old row.key (BinCache.inserted old.index ensureOk).1 ?_ ?_
    matched.matches base quote outside ?_
  · have := admitted.positive
    simp only [Side.bin,deposit,BinLedger.Updates.issue]
    split <;> simp_all <;> omega
  · intro j ne
    split <;> simp [ne]
  · simpa [cash, pair, AuctionSettlement.Projection.leg] using run

def redeemKeys (m : Market n) (k : Int) (shares total : Nat) :=
  if shares = total then retireKeys m k else m

def redeemIndex (s : BinCache.Pool) (k : Int) (shares total : Nat) :=
  if shares = total then retire s k else some s

theorem redeem (old : Sound m a) (row : Row m a k b q)
    (index : redeemIndex a.cache k shares b.total = some c)
    (ub : 0 < tb) (uq : 0 < tq)
    (ok : withdraw b q shares tb tq = some (x,y))
    (outside : owner ≠ m.vault)
    (run : Ledger.run m.auth a.ledger
      (pair m.vault owner (m.asset true) (m.asset false) x.2 y.2) = some after) :
    Sound (redeemKeys m k shares b.total) (posted a k x.1.bin y.1.bin c after) := by
  have h := same old row
  unfold withdraw at ok
  dsimp only at ok
  split at ok
  · rename_i allowed
    obtain ⟨pos, own, supply, _⟩ := allowed
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    have base : Edits (a.inventory k true) (remove b shares tb).1.bin 0 (remove b shares tb).2 := by
      rw [row.base]
      exact one (.remove _ _ _ _ b.left b.current b.right shares tb pos own ub)
    have quote : Edits (a.inventory k false) (remove q shares tq).1.bin 0 (remove q shares tq).2 := by
      rw [row.quote]
      exact one (.remove _ _ _ _ q.left q.current q.right shares tq pos (h.shares ▸ own) uq)
    have matched : Same (remove b shares tb).1 (remove q shares tq).1 :=
      ⟨congrArg (fun n => n - shares) h.total, h.left,
        congrArg (fun n => n - shares) h.shares,h.right⟩
    have live : k ∈ m.live := (old.indexed k row.key).mpr (by rw [row.base]; exact Nat.lt_of_lt_of_le pos supply)
    unfold redeemIndex at index
    unfold redeemKeys
    by_cases last : shares = b.total
    · rw [ite_eq_left last] at index ⊢
      refine commit old row.key (BinCache.removed old.index index).1 ?_ ?_
        matched.matches base quote outside ?_
      · simp [old.index.links.next.unique.mem_erase_iff, Side.bin, remove, BinLedger.Updates.retire, last]
      · intro j ne
        simp [old.index.links.next.unique.mem_erase_iff, ne]
      · simpa [cash, pair, AuctionSettlement.Projection.leg] using run
    · rw [ite_eq_right last] at index ⊢
      cases Option.some.inj index
      refine commit (incl := m.included) old row.key old.index ?_ (fun _ _ => Iff.rfl)
        matched.matches base quote outside ?_
      · simp [live, Side.bin, remove, BinLedger.Updates.retire]; omega
      · simpa [cash, pair, AuctionSettlement.Projection.leg] using run
  · contradiction

theorem collect (old : Sound m a) (row : Row m a k b q)
    (ub : 0 < tb) (uq : 0 < tq)
    (ok : collectPair b q tb tq = (x,y))
    (outside : owner ≠ m.vault)
    (run : Ledger.run m.auth a.ledger
      (pair m.vault owner (m.asset true) (m.asset false) x.2 y.2) = some after) :
    Sound m (posted a k x.1.bin y.1.bin a.cache after) := by
  have h := same old row
  have checked :
      Edits b.bin x.1.bin 0 x.2 ∧ Edits q.bin y.1.bin 0 y.2 ∧
      Same x.1 y.1 ∧ x.1.total = b.total := by
    unfold collectPair at ok
    dsimp only at ok
    split at ok
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
      exact ⟨.start _, .start _, h, rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
      exact ⟨one (.claim _ _ _ _ b.left b.current b.right tb ub),
        one (.claim _ _ _ _ q.left q.current q.right tq uq),
        ⟨h.total,h.left,h.shares,h.right⟩,rfl⟩
  obtain ⟨base,quote,matched,total⟩ := checked
  rw [← row.base] at base
  rw [← row.quote] at quote
  refine commit (incl := m.included) old row.key old.index ?_ (fun _ _ => Iff.rfl)
    matched.matches base quote outside ?_
  · rw [old.indexed k row.key, row.base]
    exact (congrArg (0 < ·) total.symm).to_iff
  · simpa [cash, pair, AuctionSettlement.Projection.leg] using run

def empty (m : Market n) (s : BinCache.Pool) : State n :=
  ⟨s, fun _ _ => BinLedger.empty, m.initial⟩

/-- The finite key list is a proof device. Before the first deposit each
    physical bin is all zero and the price cache has no live keys. -/
theorem initialized {id step : Int} (unregistered : m.live = [])
    (started : BinCache.Projection.init id step = some c) (outside : owner ≠ m.vault) :
    Sound m (empty m c) := by
  have keys (ks : List Int) :
      Batch [] (ks.map fun _ => BinLedger.empty) 0 0 := by
    induction ks with
    | nil => exact .start _
    | cons _ _ ih => exact .fresh ih
  refine ⟨⟨unregistered.symm ▸ BinCache.initialized started, ?_, fun _ _ => rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩, ?_⟩
  · intro d
    exact .commit (ops := []) .start (keys m.keys) outside (by simp [BinLedger.project,
      BinLedger.leg]) rfl
  · simp [unregistered, empty, BinLedger.empty]

def register (b : Bin) : Bin :=
  {b with positions := ⟨0,0,0⟩ :: b.positions}

def fresh (a : State n) (k : Int) :=
  posted a k (register (a.inventory k true)) (register (a.inventory k false)) a.cache a.ledger

/-- Materialize the empty_position default in both projections. There
    are no fees to settle on a zero-share row. -/
theorem registered (old : Sound m a) (key : k ∈ m.keys) (outside : owner ≠ m.vault) :
    Sound m (fresh a k) := by
  have h := old.paired k key
  have equal : Matches (register (a.inventory k true)) (register (a.inventory k false)) :=
    ⟨h.total,congrArg (fun l => 0 :: l) h.positions⟩
  refine commit (incl := m.included) old key old.index (old.indexed k key) (fun _ _ => Iff.rfl)
    equal (one (.register _)) (one (.register _)) outside ?_
  rfl

def newSide (b : Bin) : Side :=
  ⟨b.reserve,b.pot,b.growth,b.total,[],⟨0,0,0⟩,b.positions⟩

theorem fresh_row (key : k ∈ m.keys) (old : Sound m a) :
    Row m (fresh a k) k (newSide (a.inventory k true)) (newSide (a.inventory k false)) := by
  have lengths := congrArg List.length (old.paired k key).positions
  refine ⟨key, ?_, ?_, ?_⟩
  · simp [fresh, posted, store, newSide, register, Side.bin]
  · simp [fresh, posted, store, newSide, register, Side.bin]
  · simpa [newSide] using lengths

/-- Crossing any number of swaps, routed transfers and governor movements
    preserves the share list of each physical bin, including dormant bins. -/
theorem swapped (old : Sound m a) (ops : SwapHistory.History m a z) : Sound m z := by
  obtain ⟨pool, fixed, _⟩ := SwapHistory.preserved old.toSound ops
  refine ⟨pool, fun j mem => ?_, fun j mem => ?_⟩
  · have h := old.paired j mem
    exact ⟨(fixed j true).1.trans (h.total.trans (fixed j false).1.symm),
      by rw [(fixed j true).2, (fixed j false).2, h.positions]⟩
  · rw [(fixed j true).1, old.indexed j mem]

/-- Surplus relative to a particular bin includes all other physical keys,
    even if their reserves have been retired but LP fees are still due. -/
def rest (m : Market n) (a : State n) (k : Int) (d : Bool) :=
  m.initial.balance (m.asset d) m.vault +
    BinLedger.assets (SwapHistory.book (m.keys.erase k) a.inventory d)

private theorem partition {keys : List Int} (f : Int → Nat) (mem : k ∈ keys) :
    (keys.map f).sum = ((keys.erase k).map f).sum + f k := by
  induction keys with
  | nil => cases mem
  | cons j js ih =>
    by_cases eq : j = k
    · simp [eq,Nat.add_comm]
    · have prev := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      simp [eq,prev,Nat.add_assoc]

theorem backed (old : Sound m a) (row : Row m a k b q) :
    Liquidity.Backed b q a.ledger m.vault (m.asset true) (m.asset false)
      (rest m a k true) (rest m a k false) := by
  have both (d : Bool) :
      a.ledger.balance (m.asset d) m.vault =
        rest m a k d + BinLedger.held (a.inventory k d) := by
    rw [(BinLedger.custody (old.accounts d)).2.1]
    simp only [rest, SwapHistory.book, BinLedger.assets, List.map_map, Function.comp_def,
      partition (fun j => BinLedger.held (a.inventory j d)) row.key, Nat.add_assoc]
  exact ⟨consistent old row, by rw [both, row.base], by rw [both, row.quote]⟩

/-- The slot number is counted from the end, so adding a default row at
    the front cannot change an older position's owner. -/
def lookup (a : State n) (k : Int) (d : Bool) (i : Nat) :=
  (a.inventory k d).positions.reverse[i]?

theorem select (row : Row m a k b q) :
    lookup a k true b.right.length = some b.current ∧
    lookup a k false b.right.length = some q.current := by
  have at_slot (s : Side) : s.bin.positions.reverse[s.right.length]? = some s.current := by
    simp only [Side.bin, List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [List.getElem?_append_right (by simp)]
    simp
  unfold lookup
  rw [row.base, row.quote]
  exact ⟨at_slot b, by rw [row.slot]; exact at_slot q⟩

theorem fresh_preserves {i : Nat} {p : Position} {d : Bool} {j : Int}
    (present : lookup a k d i = some p) : lookup (fresh a j) k d i = some p := by
  unfold lookup at *
  by_cases eq : k = j
  · subst j
    have bound := List.getElem?_eq_some_iff.mp present
    cases d <;> simp only [fresh, posted, store, ite_true, Bool.false_eq_true,
      ite_false, register, List.reverse_cons] <;>
      rw [List.getElem?_append_left bound.choose] <;> exact present
  · simpa [fresh,posted,store,eq] using present

structure Config (n : Nat) where
  initial : Int
  step : Int
  executor : Fin n
  reservedSlot : Nat
  owner : Int → Nat → Fin n
  baseTick : Nat
  quoteTick : Nat
  basePositive : 0 < baseTick
  quotePositive : 0 < quoteTick

variable {cfg : Config n} {venue : Market n}

/-- The ordinary, bootstrap and launchpad routes all use the same share
    arithmetic. The launchpad route uses one reserved ID and executor. -/
structure Deposit (cfg : Config n) (a : State n) (c : BinCache.Pool)
    (slot : Nat) (r : Request) (owner : Fin n) (launch : Bool) : Prop where
  caller : cfg.owner r.bin slot = owner
  routeOk : route launch (decide (r.bin = cfg.initial ∧ slot = cfg.reservedSlot))
    owner cfg.executor cfg.initial r = true
  active : r.active = a.cache.active
  indexed : ensure a.cache r.bin = some c
  price : c.cache r.bin = some r.price
  base : r.baseTick = cfg.baseTick
  quote : r.quoteTick = cfg.quoteTick
  fee : r.pips < 1000000

theorem deposit_terms {launch : Bool} (old : Sound m a) (slot : Nat)
    (call : Deposit cfg a c slot r owner launch) :
    Liquidity.Market r ∧
    (launch = true ↔ r.bin = cfg.initial ∧ slot = cfg.reservedSlot) ∧
    (launch = true → owner = cfg.executor ∧ r.bin = cfg.initial ∧
      0 < r.base ∧ 0 < r.quote ∧ r.minimum = 0) := by
  have price := (BinCache.inserted old.index call.indexed).1.prices _ _ call.price
  obtain ⟨reserved, launchOnly⟩ := Liquidity.routing call.routeOk
  refine ⟨⟨(BinPrice.range price).1, by rw [call.base]; exact cfg.basePositive,
    by rw [call.quote]; exact cfg.quotePositive, call.fee⟩, ?_, launchOnly⟩
  rw [reserved, decide_eq_true_eq]

/-- All successful LP calls and arbitrary blocks of SwapHistory operations
    share one chronological ledger. Materializing a new position is a ghost
    step before its first deposit. Rolled-back calls contribute no step. -/
inductive History (cfg : Config n) (venue : Market n) : Market n → State n → Prop where
  | init {c : BinCache.Pool} {user : Fin n} (zero : venue.live = [])
      (started : BinCache.Projection.init cfg.initial cfg.step = some c)
      (outside : user ≠ venue.vault) : History cfg venue venue (empty venue c)
  | allocate {m : Market n} {a : State n} {k : Int}
      (prior : History cfg venue m a) (key : k ∈ m.keys)
      (owner : cfg.owner k (a.inventory k true).positions.length ≠ m.vault) :
      History cfg venue m (fresh a k)
  | deposit {m : Market n} {a : State n} {c : BinCache.Pool} {r : Request}
      {b q : Side} {owner : Fin n} {launch : Bool} {t : Terms} {after : Ledger.State n}
      (prior : History cfg venue m a) (row : Row m a r.bin b q)
      (call : Deposit cfg a c b.right.length r owner launch)
      (ok : accept r b.reserve q.reserve b.total = some t)
      (size : sized (b.current.shares + t.minted) = true)
      (outside : owner ≠ m.vault)
      (run : Ledger.run m.auth a.ledger
        (pair owner m.vault (m.asset true) (m.asset false) r.base r.quote) = some after) :
      History cfg venue (ensureKeys m r.bin row.key)
        (posted a r.bin (deposit b r.base t.fb t.minted).bin
          (deposit q r.quote t.fq t.minted).bin c after)
  | redeem {m : Market n} {a : State n} {c : BinCache.Pool} {k : Int}
      {b q : Side} {owner : Fin n} {shares : Nat} {x y : Side × Nat} {after : Ledger.State n}
      (prior : History cfg venue m a) (row : Row m a k b q)
      (caller : cfg.owner k b.right.length = owner)
      (index : redeemIndex a.cache k shares b.total = some c)
      (ok : withdraw b q shares cfg.baseTick cfg.quoteTick = some (x,y))
      (outside : owner ≠ m.vault)
      (run : Ledger.run m.auth a.ledger
        (pair m.vault owner (m.asset true) (m.asset false) x.2 y.2) = some after) :
      History cfg venue (redeemKeys m k shares b.total) (posted a k x.1.bin y.1.bin c after)
  | claim {m : Market n} {a : State n} {k : Int}
      {b q : Side} {owner : Fin n} {x y : Side × Nat} {after : Ledger.State n}
      (prior : History cfg venue m a) (row : Row m a k b q)
      (caller : cfg.owner k b.right.length = owner)
      (ok : collectPair b q cfg.baseTick cfg.quoteTick = (x,y))
      (outside : owner ≠ m.vault)
      (run : Ledger.run m.auth a.ledger
        (pair m.vault owner (m.asset true) (m.asset false) x.2 y.2) = some after) :
      History cfg venue m (posted a k x.1.bin y.1.bin a.cache after)
  | swaps {m : Market n} {a z : State n} (prior : History cfg venue m a)
      (ops : SwapHistory.History m a z) : History cfg venue m z

structure Preserved (venue m : Market n) (a : State n) : Prop where
  sound : Sound m a
  asset : m.asset = venue.asset
  vault : m.vault = venue.vault
  keys : m.keys = venue.keys
  initial : m.initial = venue.initial
  auth : m.auth = venue.auth
  frame : AuctionSettlement.Frame m.initial a.ledger (m.asset true) (m.asset false)

private theorem extend (old : Preserved venue m a)
    (frame : AuctionSettlement.Frame a.ledger after (m.asset true) (m.asset false)) :
    AuctionSettlement.Frame m.initial after (m.asset true) (m.asset false) :=
  ⟨fun d => (frame.1 d).trans (old.frame.1 d),
    fun d base quote => (frame.2 d base quote).trans (old.frame.2 d base quote)⟩

theorem preserved (h : History cfg venue m a) : Preserved venue m a := by
  induction h with
  | init zero started outside =>
    exact ⟨initialized zero started outside, rfl,rfl,rfl,rfl,rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  | allocate _ key outside old =>
    exact ⟨registered old.sound key outside, old.asset, old.vault, old.keys, old.initial, old.auth, old.frame⟩
  | deposit _ row call ok _ outside run old =>
    have market := (deposit_terms old.sound _ call).1
    have frame := (Liquidity.added (backed old.sound row) market outside
      (by exact Market.distinct _) ok run).2.2.2.2.2
    have cumulative := extend old frame
    exact ⟨add old.sound row call.indexed market ok outside run,
      old.asset, old.vault, old.keys, old.initial, old.auth, cumulative⟩
  | @redeem m a c k b q owner shares x y after _ row _ index ok outside run old =>
    have both := redeem old.sound row index cfg.basePositive cfg.quotePositive ok outside run
    have frame := (AuctionSettlement.legs outside.symm m.distinct run).2.2
    unfold redeemKeys at both ⊢
    have cumulative := extend old frame
    by_cases last : shares = b.total <;> simp only [last, ite_true, ite_false] at both ⊢ <;>
      exact ⟨both,old.asset,old.vault,old.keys,old.initial,old.auth,cumulative⟩
  | @claim m _ _ _ _ _ _ _ _ _ row _ ok outside run old =>
    have frame := (AuctionSettlement.legs outside.symm m.distinct run).2.2
    exact ⟨collect old.sound row cfg.basePositive cfg.quotePositive ok outside run,
      old.asset, old.vault, old.keys, old.initial, old.auth, extend old frame⟩
  | swaps _ ops old =>
    have frame := (SwapHistory.preserved old.sound.toSound ops).2.2
    exact ⟨swapped old.sound ops, old.asset, old.vault, old.keys, old.initial, old.auth, extend old frame⟩

/-- Both custody histories are derived from one common initialization and
    chronological sequence. This includes the LP positions holding fees
    after full redemption, even if a later order trades through that key. -/
theorem custody (h : History cfg venue m a) (d : Bool) :
    let asset := venue.asset d
    let bins := SwapHistory.book venue.keys a.inventory d
    BinLedger.History asset venue.vault venue.auth venue.initial bins a.ledger ∧
    a.ledger.balance asset venue.vault = venue.initial.balance asset venue.vault +
      BinLedger.assets bins ∧
    venue.initial.balance asset venue.vault * BinFees.scale + BinLedger.obligations bins ≤
      a.ledger.balance asset venue.vault * BinFees.scale ∧
    a.ledger.supply asset = venue.initial.supply asset := by
  obtain ⟨safe,assets,vault,keys,initial,auth,_⟩ := preserved h
  dsimp only
  rw [← assets, ← vault, ← keys, ← initial, ← auth]
  obtain ⟨balance,funded,supply,_⟩ := SwapHistory.custody safe.toSound .first d
  exact ⟨safe.accounts d, balance, funded, supply⟩

/-- Exactly the bins with shares appear in the live price registry.
    Retirement does not require old fee credits to vanish. -/
theorem membership (h : History cfg venue m a) (key : k ∈ m.keys) (d : Bool) :
    (a.cache.cache k).isSome = true ↔ 0 < (a.inventory k d).total := by
  have safe := (preserved h).sound
  rw [safe.index.members, safe.indexed k key]
  cases d
  · rw [(safe.paired k key).total]
  · rfl

variable {l l' : Ledger.State n} {auth : Ledger.Admit n} {op : Ledger.Op n}
  {asset : Ledger.Asset} {ops : List (Ledger.Op n)}

private theorem defined (ok : Ledger.step auth l op = some l') :
    l'.policy op.asset ≠ .absent := by
  unfold Ledger.step at ok
  split at ok
  · rename_i gate
    have allowed := (Bool.and_eq_true_iff.mp gate).2
    cases ok
    change (if op.asset = op.asset then Ledger.nextPolicy (l.policy op.asset) op.action else _) ≠ _
    cases action : op.action <;> cases policy : l.policy op.asset <;>
      simp [action,policy,Ledger.allowed,Ledger.nextPolicy] at allowed ⊢
  · contradiction

private theorem absent_run (run : Ledger.run auth l ops = some l')
    (missing : l'.policy asset = .absent) :
    l.policy asset = .absent ∧ l'.balance asset = l.balance asset := by
  induction ops generalizing l with
  | nil =>
    cases Option.some.inj run
    exact ⟨missing,rfl⟩
  | cons op _ ih =>
    obtain ⟨mid, leg, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨absent, bal⟩ := ih tail
    have ne : asset ≠ op.asset := fun eq => defined leg (eq ▸ absent)
    obtain ⟨policy,_,same⟩ := Ledger.frame leg asset ne
    exact ⟨policy.symm.trans absent, bal.trans same⟩

private theorem ledger {bins : BinLedger.Pool} {vault : Fin n}
    (acct : BinLedger.History asset vault auth l bins l') :
    (Ledger.Backed l → Ledger.Backed l') ∧
    (l'.policy asset = .absent → l.policy asset = .absent ∧ l'.balance asset = l.balance asset) := by
  induction acct with
  | start => exact ⟨id,fun h => ⟨h,rfl⟩⟩
  | @outside _ mid _ x u v q _ _ _ leg ih =>
    refine ⟨fun h => Ledger.preserves leg (ih.1 h), fun missing => ?_⟩
    have run := absent_run (l := mid) (auth := auth) (ops := [⟨x, .transfer u v q⟩])
      (by simp [Ledger.run,leg]) missing
    obtain ⟨initial,bal⟩ := ih.2 run.1
    exact ⟨initial,run.2.trans bal⟩
  | @commit _ _ _ _ ops _ _ _ _ _ _ _ run ih =>
    refine ⟨?_, fun missing => ?_⟩
    · intro h
      have safe := Ledger.batch_preserves auth ops (ih.1 h)
      simpa [Ledger.commit,run] using safe
    · obtain ⟨pre,delta⟩ := absent_run run missing
      obtain ⟨initial,bal⟩ := ih.2 pre
      exact ⟨initial,delta.trans bal⟩

theorem ledger_backed (h : History cfg venue m a) (opening : Ledger.Backed venue.initial) :
    Ledger.Backed a.ledger :=
  (ledger (custody h true).1).1 opening

/-- All positive amounts up to a bin's reserve plus pot have both a
    registered asset and a covered debit. The old vault surplus is spare. -/
private theorem payment (safe : Sound m a) (key : k ∈ m.keys) (d : Bool) {amount : Nat}
    (bound : amount ≤ BinLedger.held (a.inventory k d)) (pos : 0 < amount) :
    a.ledger.policy (m.asset d) ≠ .absent ∧ amount ≤ a.ledger.balance (m.asset d) m.vault := by
  have cash := (BinLedger.custody (safe.accounts d)).2.1
  simp only [SwapHistory.book, BinLedger.assets, List.map_map, Function.comp_def,
    partition (fun j => BinLedger.held (a.inventory j d)) key] at cash
  refine ⟨?_, by omega⟩
  intro missing
  rw [((ledger (safe.accounts d)).2 missing).2] at cash
  omega

private theorem admitted_leg {amount : Nat} {vault recipient : Fin n}
    (ok : 0 < amount → l.policy asset ≠ .absent ∧ amount ≤ l.balance asset vault)
    (grants : TwammHistory.Granted auth l
      (AuctionSettlement.Projection.leg vault recipient asset amount ++ ops)) :
    ∃ mid, (∀ a, a ≠ asset → mid.policy a = l.policy a ∧ mid.balance a = l.balance a) ∧
      TwammHistory.Granted auth mid ops ∧
      ∀ last, Ledger.run auth mid ops = some last →
        Ledger.run auth l (AuctionSettlement.Projection.leg vault recipient asset amount ++ ops) =
          some last := by
  by_cases pos : 0 < amount
  · simp only [AuctionSettlement.Projection.leg, pos, ite_true, List.cons_append, List.nil_append,
      TwammHistory.Granted] at grants
    have existsMid : ∃ mid, Ledger.step auth l ⟨asset,.transfer vault recipient amount⟩ = some mid := by
      obtain ⟨registered,bound⟩ := ok pos
      simp [Ledger.step,Ledger.allowed,grants.1,registered,bound,pos]
    obtain ⟨mid,paid⟩ := existsMid
    refine ⟨mid, fun a diff => ⟨(Ledger.frame paid a diff).1,(Ledger.frame paid a diff).2.2⟩,
      grants.2 mid paid, ?_⟩
    intro last run
    simpa [AuctionSettlement.Projection.leg, pos, Ledger.run, paid] using run
  · simp [AuctionSettlement.Projection.leg,pos] at grants ⊢
    exact ⟨l,by simp, grants, fun _ h => h⟩

/-- For two different assets the first payment cannot reduce the amount
    available for the second. Authorization is checked in sequence. -/
private theorem payment_pair {base quote : Nat} (safe : Sound m a) (row : Row m a k b q)
    (bh : base ≤ BinLedger.held b.bin) (qh : quote ≤ BinLedger.held q.bin)
    (grants : TwammHistory.Granted m.auth a.ledger
      (pair m.vault owner (m.asset true) (m.asset false) base quote)) :
    ∃ last, Ledger.run m.auth a.ledger
      (pair m.vault owner (m.asset true) (m.asset false) base quote) = some last := by
  rw [← row.base] at bh
  rw [← row.quote] at qh
  unfold pair at grants ⊢
  obtain ⟨mid,frame,more,first⟩ := admitted_leg (payment safe row.key true bh) grants
  have untouched := frame _ m.distinct.symm
  have enough (pos : 0 < quote) :
      mid.policy (m.asset false) ≠ .absent ∧ quote ≤ mid.balance (m.asset false) m.vault := by
    rw [untouched.1,untouched.2]
    exact payment safe row.key false qh pos
  obtain ⟨last,_,_,second⟩ := admitted_leg (recipient := owner) (auth := m.auth)
    (ops := []) enough (by simpa using more)
  exact ⟨last, first _ (by simpa using second last rfl)⟩

private theorem paid_le {i j total : Nat} (h : i + j = total) : j ≤ total := by omega

def payments (m : Market n) (owner : Fin n) (x y : Side × Nat) :=
  pair m.vault owner (m.asset true) (m.asset false) x.2 y.2

/-- Every accepted positive redemption has enough funds and a valid index
    update. In particular the final LP can retire the active key. The two
    transfers only need the corresponding host permissions. -/
theorem redeem_funded (h : History cfg venue m a) (row : Row m a k b q)
    (caller : cfg.owner k b.right.length = owner) (outside : owner ≠ m.vault)
    (ok : withdraw b q shares cfg.baseTick cfg.quoteTick = some (x,y))
    (grants : TwammHistory.Granted m.auth a.ledger (payments m owner x y)) :
    ∃ c after, redeemIndex a.cache k shares b.total = some c ∧
      Ledger.run m.auth a.ledger (payments m owner x y) = some after ∧
      History cfg venue (redeemKeys m k shares b.total) (posted a k x.1.bin y.1.bin c after) ∧
      Liquidity.PaidOut b q x y a.ledger after m.vault owner (m.asset true) (m.asset false)
        (rest m a k true) (rest m a k false) := by
  have safe := (preserved h).sound
  have valid := consistent safe row
  have funded : 0 < b.total ∧ x.2 ≤ BinLedger.held b.bin ∧ y.2 ≤ BinLedger.held q.bin := by
    unfold withdraw at ok
    dsimp only at ok
    split at ok
    · rename_i allowed
      obtain ⟨pos,own,total,_⟩ := allowed
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      have bal := (Liquidity.removed valid.baseValid pos own cfg.basePositive).2.1
      have cash := (Liquidity.removed valid.quoteValid pos (valid.position ▸ own)
        cfg.quotePositive).2.1
      exact ⟨Nat.lt_of_lt_of_le pos total,paid_le bal,paid_le cash⟩
    · contradiction
  have live : k ∈ m.live := (safe.indexed k row.key).mpr (by rw [row.base]; exact funded.1)
  have index : (redeemIndex a.cache k shares b.total).isSome = true := by
    unfold redeemIndex
    split
    · exact (BinCache.can_retire safe.index k).mpr live
    · rfl
  obtain ⟨c,update⟩ := Option.isSome_iff_exists.mp index
  obtain ⟨after,run⟩ := payment_pair safe row funded.2.1 funded.2.2 grants
  exact ⟨c,after,update,run,.redeem h row caller update ok outside run,
    (Liquidity.withdrawn (backed safe row) outside.symm m.distinct
      cfg.basePositive cfg.quotePositive ok run).1⟩

/-- A fee claim also works after retirement. All payable whole ticks are
    transferred to the owner, and an immediate repeat has no payment. -/
theorem collect_funded (h : History cfg venue m a) (row : Row m a k b q)
    (caller : cfg.owner k b.right.length = owner) (outside : owner ≠ m.vault)
    (ok : collectPair b q cfg.baseTick cfg.quoteTick = (x,y))
    (grants : TwammHistory.Granted m.auth a.ledger (payments m owner x y)) :
    ∃ after, Ledger.run m.auth a.ledger (payments m owner x y) = some after ∧
      History cfg venue m (posted a k x.1.bin y.1.bin a.cache after) ∧
      Liquidity.PaidOut b q x y a.ledger after m.vault owner (m.asset true) (m.asset false)
        (rest m a k true) (rest m a k false) ∧
      collectPair x.1 y.1 cfg.baseTick cfg.quoteTick = ((x.1,0),(y.1,0)) := by
  have safe := (preserved h).sound
  have valid := consistent safe row
  have funded : x.2 ≤ BinLedger.held b.bin ∧ y.2 ≤ BinLedger.held q.bin := by
    unfold collectPair at ok
    dsimp only at ok
    split at ok
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
      exact ⟨paid_le (Liquidity.claimed valid.baseValid cfg.basePositive).2.1,
        paid_le (Liquidity.claimed valid.quoteValid cfg.quotePositive).2.1⟩
  obtain ⟨after,run⟩ := payment_pair safe row funded.1 funded.2 grants
  have paid := Liquidity.collected (backed safe row) outside.symm m.distinct
    cfg.basePositive cfg.quotePositive ok run
  exact ⟨after,run,.claim h row caller ok outside run,paid.1,paid.2.2.2.1⟩

end SoraSwap.LiquidityHistory

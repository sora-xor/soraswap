/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionEpoch

/-!
The ordered index in capacity_before_order. An attempt has only its order
ID and a lookup table. No accumulated capacity or list of earlier orders
is supplied to the executable settlement. See AUCTION.md for assumptions.
-/
namespace SoraSwap.AuctionScan

open AuctionBook.Projection (Book Row Config)
open AuctionSettlement (Slot Epoch Receipt)
open AuctionSettlement.Projection
open AuctionEpoch (target current market Request Result prepend)
open AuctionJournal (Attempt call settleAt)
open AuctionClose (Pool)
open Ledger (State)
open AssetAccess (Entry)
open SignedHistory (Call)

structure Table where
  first : Option Nat
  name : Nat → Option Nat
  hasOwner : Nat → Bool
  storedEpoch : Nat → Option Nat
  slot : Nat → Slot

/-- order_epoch_value calls assert_order_exists first. -/
def Table.epoch (t : Table) (k : Nat) :=
  if t.hasOwner k then t.storedEpoch k else none

theorem existsIn (t : Table) (k key : Nat) :
    t.epoch k = some key ↔ t.hasOwner k = true ∧ t.storedEpoch k = some key := by
  cases ok : t.hasOwner k <;> simp [Table.epoch,ok]

def contribution (e : Epoch) (bid : Bool) (x : Slot) :=
  if x.status ≠ 2 ∧ x.bid = bid ∧ crosses e x then capacity e x else 0

/-- Check the name before looking at this row's epoch or amount. -/
def scan (t : Table) (key id : Nat) (e : Epoch) (bid : Bool) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n+1, j, acc => do
    let k ← t.name j
    if k = id then some acc else
      guard (t.epoch k = some key)
      scan t key id e bid n (j+1) (acc + contribution e bid (t.slot k))

def lookup (t : Table) (key id : Nat) (e : Epoch) (bid : Bool) :=
  t.first.bind fun j => scan t key id e bid 64 j 0

/-- A witness for the *first* occurrence. All earlier names must exist
    and belong to this epoch. No condition is placed on any later row. -/
inductive Before (t : Table) (key id : Nat) : Nat → List Slot → Prop
  | here {j} (hit : t.name j = some id) : Before t key id j []
  | next {j k rest} (hit : t.name j = some k) (other : k ≠ id)
      (same : t.epoch k = some key) (tail : Before t key id (j+1) rest) :
      Before t key id j (t.slot k :: rest)

variable {t : Table} {key id j acc v fuel : Nat} {e : Epoch} {bid : Bool}
  {xs : List Slot}

theorem found (h : Before t key id j xs) (bound : xs.length < fuel) :
    scan t key id e bid fuel j acc = some (acc + prior e bid xs) := by
  induction h generalizing fuel acc with
  | here hit =>
    cases fuel with
    | zero => omega
    | succ => simp [scan,hit,prior]
  | @next _ k _ hit other same _ ih =>
    simp only [List.length_cons] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simpa [scan,hit,other,same,guard,prior,contribution,Nat.add_assoc] using
        ih (acc := acc + contribution e bid (t.slot k)) (fuel := n) (by omega)

theorem exact_scan :
    scan t key id e bid fuel j acc = some v ↔
    ∃ pre, Before t key id j pre ∧ pre.length < fuel ∧ v = acc + prior e bid pre := by
  constructor
  · induction fuel generalizing acc j with
    | zero => simp [scan]
    | succ n ih =>
      intro ok
      cases hit : t.name j with
      | none => simp [scan,hit] at ok
      | some k =>
        by_cases same : k = id
        · subst k
          simp [scan,hit] at ok
          exact ⟨[],.here hit,by simp,by simp [prior,ok]⟩
        by_cases valid : t.epoch k = some key
        · simp [scan,hit,same,guard,valid] at ok
          obtain ⟨pre,seen,small,value⟩ := ih ok
          exact ⟨_,.next hit same valid seen,by simp [small],
            by simpa [prior,contribution,Nat.add_assoc] using value⟩
        · simp [scan,hit,same,guard,valid] at ok
          contradiction
  · rintro ⟨_,seen,small,rfl⟩
    exact found seen small

theorem exact_lookup : lookup t key id e bid = some v ↔
    ∃ j pre, t.first = some j ∧ Before t key id j pre ∧
      pre.length < 64 ∧ v = prior e bid pre := by
  simp [lookup,Option.bind_eq_some_iff,exact_scan,exists_and_left]

variable {n : Nat} {p : Pool n} {b : Book n} {c : Config} {paid : List Nat}
  {origin initial : State n} {o : Row n} {i : Nat}

/-- Representation of the current epoch's indexed rows. Unrelated store
    entries are arbitrary. The free stack may contain cancelled rows. -/
structure Indexed (t : Table) (c : Config) (b : Book n) (paid : List Nat) : Prop where
  first : t.first = some c.first
  rows : ∀ i o, b.rows[i]? = some o → t.name (c.first+i) = some o.id ∧
    t.epoch o.id = some c.epoch ∧ t.slot o.id = current paid o

def table (c : Config) (b : Book n) (paid : List Nat) : Table where
  first := some c.first
  name j := if j < c.first then none else (b.rows[j-c.first]?).map Row.id
  hasOwner k := (b.lookup k).isSome
  storedEpoch k := (b.lookup k).map fun _ => c.epoch
  slot k := ((b.lookup k).map fun x => current paid x.1).getD ⟨false,0,0,0⟩

theorem indexed (book : AuctionBook.Reachable p c origin b initial) :
    Indexed (table c b paid) c b paid := by
  refine ⟨rfl,fun j x h => ?_⟩
  simp [Table.epoch,table,h,((AuctionBook.safe book).layout.forward j x h).1]

private theorem ordered {pre post : List (Row n)}
    (rows : ∀ i x, (pre ++ o :: post)[i]? = some x → t.name (j+i) = some x.id ∧
      t.epoch x.id = some key ∧ t.slot x.id = current paid x)
    (other : ∀ x ∈ pre, x.id ≠ id) (same : o.id = id) :
    Before t key id j (pre.map (current paid)) := by
  induction pre generalizing j with
  | nil =>
    have name := (rows 0 o rfl).1
    exact .here (by simpa [same] using name)
  | cons x pre ih =>
    obtain ⟨name,epoch,slot⟩ := rows 0 x rfl
    rw [List.map_cons,← slot]
    refine .next name (other x List.mem_cons_self) epoch (ih ?_ ?_)
    · intro k y hy
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using rows (k+1) y hy
    · exact fun y hy => other y (List.mem_cons_of_mem x hy)

theorem located (book : AuctionBook.Reachable p c origin b initial)
    (rows : Indexed t c b paid) (hit : target b paid id = some (o,i)) :
    lookup t c.epoch id e bid = some (prior e bid (b.rows.take i |>.map (current paid))) := by
  obtain ⟨read,live,_⟩ := AuctionEpoch.selected hit
  obtain ⟨bound,same,l,r,parts,size,other,_⟩ := AuctionBook.locate book read live
  rw [parts,← size,List.take_left]
  refine exact_lookup.mpr ⟨_,_,rows.first,ordered (post := r) ?_ other same,by simp [size,bound],rfl⟩
  rw [← parts]
  exact rows.rows

/-- A skipped order receives a refund without touching the index. -/
def price (t : Table) (key id : Nat) (e : Epoch) (x : Slot) : Option (Nat × Nat) :=
  if skipped e x then some (0,0) else do
    let cap ← lookup t key id e x.bid
    let lo := portion e (total e x) cap
    let hi := portion e (total e x) (cap + capacity e x)
    pure (hi - lo, cost e hi - cost e lo)

theorem priced (book : AuctionBook.Reachable p c origin b initial)
    (rows : Indexed t c b paid) (hit : target b paid id = some (o,i)) :
    price t c.epoch id e o.slot = some (fill e o.slot (market p e b paid o i).prefixSlots) := by
  simp only [price,located (e := e) (bid := o.slot.bid) book rows hit,fill,market]
  split <;> rfl

/-- The call journal retains proposed legs on a ledger refusal. A failed
    lookup or failed admission before the first transfer emits no legs. -/
def attempt (entry : Entry) (p : Pool n) (e : Epoch) (t : Table) (key id : Nat)
    (s : State n) (o : Row n) (a : Attempt n) : Call n × Option (Receipt × State n) :=
  let decline : Call n × Option (Receipt × State n) :=
    (⟨⟨entry,a.auth,[]⟩,a.tag⟩,none)
  if e.status = 2 ∧ o.owner = a.caller ∧ o.slot.status = 1 then
    match price t key id e o.slot with
    | none => decline
    | some f =>
      let r := receipt o.slot f
      let ops := transfers e o.slot r p.vault a.caller p.base p.quote
      if (skipped e o.slot = true ∨ 0 < total e o.slot) ∧
          o.slot.amount ≥ (if o.slot.bid then f.2 else f.1) ∧
          (p.vault ≠ a.caller ∨ ops.isEmpty) then
        (⟨⟨entry,a.auth,ops⟩,a.tag⟩,(Ledger.run a.auth s ops).map (fun z => (r,z)))
      else decline
  else decline

theorem payment (book : AuctionBook.Reachable p c origin b initial)
    (rows : Indexed t c b paid) (hit : target b paid id = some (o,i))
    (entry : Entry) (e : Epoch) (s : State n) (a : Attempt n) :
    attempt entry p e t c.epoch id s o a =
      let m := market p e b paid o i
      (call entry m o.slot a, settleAt m s o.slot a) := by
  simp only [attempt,priced (e := e) book rows hit,call,settleAt,settle,
    AuctionJournal.legs,AuctionJournal.payout,market,affordableCheck]
  grind only

/-- Re-read the current table for each request, including after failed
    settlement. Only a committed payout moves the ID into the paid set. -/
def run (entry : Entry) (p : Pool n) (e : Epoch) (b : Book n) (key : Nat)
    (read : List Nat → Table) (s : State n) (paid : List Nat) : List (Request n) → Result n
  | [] => ⟨s,paid,[]⟩
  | q :: rest =>
    match target b paid q.id with
    | none => prepend ⟨⟨entry,q.attempt.auth,[]⟩,q.attempt.tag⟩ (run entry p e b key read s paid rest)
    | some (row,_) =>
      let (x,out) := attempt entry p e (read paid) key q.id s row q.attempt
      match out with
      | none => prepend x (run entry p e b key read s paid rest)
      | some (_,z) => prepend x (run entry p e b key read z (q.id :: paid) rest)

/-- The archived index realizes exactly the ledger, paid IDs and full
    invocation trace used in the settlement and signed journal proofs. -/
theorem history (book : AuctionBook.Reachable p c origin b initial)
    {read : List Nat → Table} (indexedAt : ∀ ps, Indexed (read ps) c b ps)
    (entry : Entry) (e : Epoch) (s : State n) (paid : List Nat) (qs : List (Request n)) :
    run entry p e b c.epoch read s paid qs = AuctionEpoch.run entry p e b s paid qs := by
  induction qs generalizing paid s with
  | nil => rfl
  | cons q rest ih =>
    cases found : target b paid q.id with
    | none => simp only [run,AuctionEpoch.run,found,ih]
    | some pair =>
      obtain ⟨row,j⟩ := pair
      simp only [run,AuctionEpoch.run,found,payment book (indexedAt paid) found,ih]
      cases settleAt (market p e b paid row j) s row.slot q.attempt <;> rfl

theorem from_book (book : AuctionBook.Reachable p c origin b initial) (entry : Entry)
    (e : Epoch) (s : State n) (paid : List Nat) (qs : List (Request n)) :
    run entry p e b c.epoch (table c b) s paid qs = AuctionEpoch.run entry p e b s paid qs :=
  history book (fun _ => indexed book) entry e s paid qs

end SoraSwap.AuctionScan

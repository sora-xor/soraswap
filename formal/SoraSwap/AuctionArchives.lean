/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionProgress
import SoraSwap.AuctionScan

/-!
A single auction vault with any number of closed epochs, newest first.
A later epoch can be funded and archived between two settlement batches.
Names are global, including cancelled orders whose offsets were reused.
-/
namespace SoraSwap.AuctionArchives

open AuctionBook.Projection (Book Config Row slots nextIndex)
open AuctionClose (Pool pending due plus)
open AuctionClose.Projection (close)
open AuctionEpoch (current market target Request Result)
open AuctionJournal (settleAt call)
open AuctionSettlement (Epoch Receipt Slot)
open AuctionSettlement.Projection (unit)
open AuctionProgress (Grants)
open AssetAccess (Entry)
open SignedHistory (Call log)
open Ledger (State)

structure Archive (n : Nat) where
  config : Config
  book : Book n
  epoch : Epoch

variable {n : Nat} {p : Pool n} {a b : Archive n} {xs : List (Archive n)}
  {s t origin : State n} {paid : List Nat} {id i : Nat} {o : Row n}
  {q : Request n} {entry : Entry} {r : Receipt} {x : Call n}

def Closed (p : Pool n) (a : Archive n) :=
  ∃ u v native now time disable,
    AuctionBook.Reachable p a.config u a.book v ∧
    close a.config.grid (slots a.book) native 1 a.config.deadline now =
      some ⟨some (a.epoch,time),disable⟩

/-- Inputs to the new epoch supplied from global storage. The archived
    name domain includes every order ever placed, even stale records. -/
def Follows (a : Archive n) (xs : List (Archive n)) :=
  ∀ b ∈ xs, b.config.epoch < a.config.epoch ∧
    nextIndex b.config b.book ≤ a.config.first ∧
    b.epoch.baseScale = a.epoch.baseScale ∧ b.epoch.quoteScale = a.epoch.quoteScale ∧
    ∀ id, b.book.lookup id ≠ none → a.config.reserved id = true

open AuctionBook.Projection (write release cancelled submit cancel configure)

/-- Reservation is checked at submission and survives cancellations
    and offset reuse throughout the new book. -/
theorem reserved {c : Config} {book : Book n}
    (reachable : AuctionBook.Reachable p c s book t) (old : c.reserved id = true) :
    book.lookup id = none := by
  induction reachable with
  | openEpoch ok =>
    unfold configure at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | @place prior _ _ _ _ _ _ _ k _ _ _ _ ok ih =>
    unfold submit at ok
    split at ok
    · rename_i guard
      have fresh : id ≠ k := by
        intro eq
        subst k
        simp [old] at guard
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      unfold AuctionBook.Projection.insert
      split <;> simp [write,fresh,ih]
    · contradiction
  | @revoke prior _ _ _ _ _ _ k history ok ih =>
    unfold cancel at ok
    cases read : prior.lookup k with
    | none => simp [read] at ok
    | some pair =>
      obtain ⟨row,j⟩ := pair
      simp only [read,bind,Option.bind] at ok
      split at ok
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
        cases eq
        have ne : id ≠ row.id := by
          intro h
          have key := ((AuctionBook.safe history).layout.reverse k row j read).1
          rw [h,key,read] at ih
          contradiction
        simp [release,cancelled,write,ne,ih]
      · contradiction

inductive Family (p : Pool n) : List (Archive n) → Prop
  | empty : Family p []
  | add {a : Archive n} {xs : List (Archive n)} :
      Family p xs → Closed p a → Follows a xs → Family p (a :: xs)

theorem Family.closed (f : Family p xs) (mem : a ∈ xs) : Closed p a := by
  induction f with
  | empty => contradiction
  | add _ good _ ih => exact (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ good) ih

theorem disjoint (newer : Closed p a) (next : Follows a xs) (mem : b ∈ xs)
    (old : b.book.lookup id ≠ none) : a.book.lookup id = none := by
  obtain ⟨_,_,_,_,_,_,book,_⟩ := newer
  exact reserved book ((next b mem).2.2.2.2 id old)

/-- A representation of the global OrderEpoch lookup. Its arguments contain
    only the order ID and the immutable set of archived books. -/
def route (id : Nat) : List (Archive n) → Option (Archive n)
  | [] => none
  | a :: rest => if (a.book.lookup id).isSome then some a else route id rest

theorem routed (f : Family p xs) :
    route id xs = some a ↔ a ∈ xs ∧ a.book.lookup id ≠ none := by
  induction f with
  | empty => simp [route]
  | @add b ys _ good next ih =>
    cases read : b.book.lookup id with
    | none =>
      simp only [route,read,Option.isSome_none,Bool.false_eq_true,ite_false,ih,List.mem_cons]
      grind
    | some data =>
      simp only [route,read,Option.isSome_some,ite_true,Option.some.injEq,List.mem_cons]
      constructor
      · rintro rfl
        exact ⟨.inl rfl,by simp [read]⟩
      · rintro ⟨he | mem,hit⟩
        · exact he.symm
        · rw [disjoint good next mem hit] at read
          contradiction

/-- The host supplies the stored order epoch, including for cancelled
    names. The second condition excludes records outside this family. -/
def Keys (xs : List (Archive n)) (stored : Nat → Option Nat) : Prop :=
  (∀ a ∈ xs, ∀ id, a.book.lookup id ≠ none → stored id = some a.config.epoch) ∧
  (∀ id key, stored id = some key → ∃ a ∈ xs, a.book.lookup id ≠ none)

private theorem byKey (f : Family p xs) (mem : a ∈ xs) :
    xs.find? (fun b => b.config.epoch == a.config.epoch) = some a := by
  induction f with
  | empty => contradiction
  | @add b ys _ _ next ih =>
    rcases List.mem_cons.mp mem with rfl | earlier
    · simp
    · have ne := Nat.ne_of_gt (next a earlier).1
      simp [ne,ih earlier]

/-- Resolve the stored epoch ID among archived close records. The order
    request itself has no epoch argument that can override this selection. -/
theorem viaEpoch {stored : Nat → Option Nat} (f : Family p xs) (keys : Keys xs stored) :
    (stored id).bind (fun key => xs.find? (fun b => b.config.epoch == key)) = route id xs := by
  cases h : stored id with
  | none =>
    cases r : route id xs with
    | none => rfl
    | some a =>
      obtain ⟨mem,hit⟩ := (routed f).mp r
      rw [keys.1 a mem id hit] at h
      contradiction
  | some key =>
    obtain ⟨a,mem,hit⟩ := keys.2 id key h
    rw [keys.1 a mem id hit] at h
    cases h
    rw [(routed f).mpr ⟨mem,hit⟩]
    exact byKey f mem

def active (a : Archive n) (paid : List Nat) := a.book.rows.map (current paid)

def scaled (e : Epoch) (d : Nat × Nat) :=
  (d.1 * unit e.baseScale, d.2 * unit e.quoteScale)

def liability (a : Archive n) (paid : List Nat) :=
  scaled a.epoch (pending a.epoch [] (active a paid))

def total (paid : List Nat) : List (Archive n) → Nat × Nat
  | [] => (0,0)
  | a :: rest => plus (liability a paid) (total paid rest)

private theorem rows_same (missing : ∀ o ∈ a.book.rows, o.id ∉ paid) :
    active a paid = slots a.book := by
  unfold active slots
  apply List.map_congr_left
  intro o mem
  simp [current,missing o mem]

private theorem unchanged (good : Closed p a) (absent : a.book.lookup id = none) :
    liability a (id :: paid) = liability a paid := by
  obtain ⟨_,_,_,_,_,_,book,_⟩ := good
  have same : active a (id :: paid) = active a paid := by
    apply List.map_congr_left
    intro row mem
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp mem
    have ne : row.id ≠ id := by
      intro eq
      have found := ((AuctionBook.safe book).layout.forward j row h).1
      rw [eq,absent] at found
      contradiction
    simp [current,ne]
  rw [liability,same]
  rfl

def claim (a : Archive n) (paid : List Nat) (o : Row n) (i : Nat) :=
  scaled a.epoch (due a.epoch ((a.book.rows.take i).map (current paid)) o.slot)

/-- The claim is measured in ledger units. Other archives contribute
    identically on both sides. This statement precedes host admission. -/
theorem debit (f : Family p xs) (mem : a ∈ xs)
    (hit : target a.book paid id = some (o,i)) :
    total paid xs = plus (claim a paid o i) (total (id :: paid) xs) := by
  have own : a.book.lookup id ≠ none := by rw [(AuctionEpoch.selected hit).1]; simp
  induction f with
  | empty => contradiction
  | @add b ys family good next ih =>
    rcases List.mem_cons.mp mem with eq | earlier
    · subst b
      have newer := good
      obtain ⟨_,_,_,_,_,_,book,_⟩ := good
      obtain ⟨_,_,_,right,before,after⟩ := AuctionEpoch.position book hit
      have absent (c) (h : c ∈ ys) : c.book.lookup id = none := by
        exact Classical.byContradiction fun seen => own (disjoint newer next h seen)
      have other : total (id :: paid) ys = total paid ys := by
        suffices ∀ zs : List (Archive n), (∀ c ∈ zs, c ∈ ys) →
            total (id :: paid) zs = total paid zs from this ys (fun _ h => h)
        intro zs
        induction zs with
        | nil => exact fun _ => rfl
        | cons c zs tail =>
          intro incl
          have h := incl c List.mem_cons_self
          rw [total,total,unchanged (family.closed h) (absent c h),
            tail (fun d hd => incl d (List.mem_cons_of_mem _ hd))]
      rw [total,total,other]
      simp only [liability,active,before,after,AuctionClose.consume _ _ (AuctionEpoch.selected hit).2.1,
        List.nil_append,claim,scaled,plus,Nat.add_mul,Nat.add_assoc]
    · have gone := disjoint good next earlier own
      rw [total,total,unchanged good gone,ih earlier]
      simp only [plus,Nat.add_left_comm]

/-- Extra balances remain available to their original purpose. The
    archive family accounts for every outstanding unit above the extras. -/
structure Safe (p : Pool n) (origin : State n) (xs : List (Archive n)) (s : State n)
    (paid : List Nat) : Prop where
  family : Family p xs
  unique : paid.Nodup
  known : ∀ id ∈ paid, ∃ a ∈ xs, a.book.lookup id ≠ none
  base : s.balance p.base p.vault = origin.balance p.base p.vault + (total paid xs).1
  quote : s.balance p.quote p.vault = origin.balance p.quote p.vault + (total paid xs).2
  unlisted : AuctionProgress.Unlisted p origin s

theorem start (p : Pool n) (origin : State n) : Safe p origin [] origin [] :=
  ⟨.empty,by simp,by simp,rfl,rfl,fun _ _ => rfl⟩

private theorem transfer {asset amount : Nat} {src dst : Fin n} {auth : Ledger.Admit n}
    (before : AuctionProgress.Unlisted p origin s)
    (ok : Ledger.step auth s ⟨asset,.transfer src dst amount⟩ = some t) :
    AuctionProgress.Unlisted p origin t := by
  intro key missing
  by_cases eq : key = asset
  · subst key
    rw [Ledger.transfer_policy ok] at missing
    simp [Ledger.step,Ledger.allowed,missing] at ok
  obtain ⟨policy,_,bal⟩ := Ledger.frame ok key eq
  rw [bal]
  exact before key (policy.symm.trans missing)

private theorem moves {auth : Ledger.Admit n} {ops : List (Ledger.Op n)}
    (before : AuctionProgress.Unlisted p origin s)
    (only : ∀ op ∈ ops, AssetTrace.kind op.action = .transfer)
    (ok : Ledger.run auth s ops = some t) : AuctionProgress.Unlisted p origin t := by
  induction ops generalizing s with
  | nil => cases ok; exact before
  | cons op ops ih =>
    obtain ⟨u,moved,tail⟩ := Option.bind_eq_some_iff.mp ok
    refine ih ?_ (fun x h => only x (List.mem_cons_of_mem _ h)) tail
    have k := only op List.mem_cons_self
    obtain ⟨asset,action⟩ := op
    cases action <;> first | exact transfer before moved | contradiction

private theorem contributions {c : Config} {book : Book n}
    (before : AuctionProgress.Unlisted p origin s)
    (history : AuctionBook.Reachable p c s book t) :
    AuctionProgress.Unlisted p origin t := by
  have move {u v : State n} {auth : Ledger.Admit n} {src dst : Fin n} {slot : Slot}
      (prev : AuctionProgress.Unlisted p origin u)
      (ok : AuctionBook.Projection.move p c.grid auth u src dst slot = some v) :
      AuctionProgress.Unlisted p origin v := by
    by_cases pos : 0 < slot.amount
    · simp only [AuctionBook.Projection.move,ite_eq_left pos] at ok
      by_cases diff : src ≠ dst
      · rw [ite_eq_left diff] at ok
        exact transfer prev ok
      · simp [diff] at ok
    simp only [AuctionBook.Projection.move,ite_eq_right pos,Option.some.injEq] at ok
    exact ok ▸ prev
  induction history with
  | openEpoch => exact before
  | place _ ok ih =>
    unfold submit at ok
    split at ok
    · obtain ⟨_,m,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact move ih m
    · contradiction
  | revoke _ ok ih =>
    obtain ⟨⟨_,_⟩,_,res⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at res
    split at res
    · obtain ⟨_,m,eq⟩ := Option.map_eq_some_iff.mp res
      cases eq
      exact move ih m
    · contradiction

/-- Compose another funded book with any previously serviced prefix.
    The same ledger finishes the prefix and funds the new epoch. -/
theorem archive {native disable : Bool} {now time : Nat}
    (prev : Safe p origin xs s paid)
    (book : AuctionBook.Reachable p a.config s a.book t)
    (closeOk : close a.config.grid (slots a.book) native 1 a.config.deadline now =
      some ⟨some (a.epoch,time),disable⟩)
    (next : Follows a xs) : Safe p origin (a :: xs) t paid := by
  have good : Closed p a := ⟨_,_,_,_,_,_,book,closeOk⟩
  have fresh : ∀ row ∈ a.book.rows, row.id ∉ paid := by
    intro row mem old
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨b,prior,known⟩ := prev.known _ old
    have found := ((AuctionBook.safe book).layout.forward j row hit).1
    rw [disjoint good next prior known] at found
    contradiction
  have eq : pending a.epoch [] (slots a.book) = AuctionClose.locked (slots a.book) := by
    rw [(AuctionClose.writes.mp closeOk).2.2.1]
    exact AuctionClose.conserved (AuctionBook.safe book).grid (AuctionBook.ready book)
  obtain ⟨base,quote⟩ := AuctionBook.funded book closeOk
  refine ⟨.add prev.family good next,prev.unique,?_,?_,?_,contributions prev.unlisted book⟩
  · intro k h
    obtain ⟨b,mem,live⟩ := prev.known k h
    exact ⟨b,List.mem_cons_of_mem _ mem,live⟩
  · simp only [total,plus,liability,rows_same fresh,eq,scaled,base,prev.base,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · simp only [total,plus,liability,rows_same fresh,eq,scaled,quote,prev.quote,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem covered (safe : Safe p origin xs s paid) (mem : a ∈ xs)
    (hit : target a.book paid id = some (o,i)) :
    origin.balance p.base p.vault + (claim a paid o i).1 ≤ s.balance p.base p.vault ∧
    origin.balance p.quote p.vault + (claim a paid o i).2 ≤ s.balance p.quote p.vault := by
  rw [safe.base,safe.quote,debit safe.family mem hit]
  simp [plus]

abbrev Read (n : Nat) := Archive n → List Nat → AuctionScan.Table

def Faithful (xs : List (Archive n)) (read : Read n) : Prop :=
  ∀ a ∈ xs, ∀ paid, AuctionScan.Indexed (read a paid) a.config a.book paid

def tables (a : Archive n) := AuctionScan.table a.config a.book

theorem indexed (f : Family p xs) : Faithful xs tables := by
  intro a mem ps
  obtain ⟨_,_,_,_,_,_,book,_⟩ := f.closed mem
  exact AuctionScan.indexed book

def dispatch (e : Entry) (p : Pool n) (xs : List (Archive n)) (read : Read n)
    (s : State n) (paid : List Nat) (q : Request n) : Call n × Option (Receipt × State n) :=
  let decline : Call n × Option (Receipt × State n) :=
    (⟨⟨e,q.attempt.auth,[]⟩,q.attempt.tag⟩,none)
  match route q.id xs with
  | none => decline
  | some a =>
    match target a.book paid q.id with
    | none => decline
    | some (o,_) =>
      AuctionScan.attempt e p a.epoch (read a paid) a.config.epoch q.id s o q.attempt

variable {read : Read n}

theorem replay (old : q.id ∈ paid) :
    dispatch entry p xs read s paid q = (⟨⟨entry,q.attempt.auth,[]⟩,q.attempt.tag⟩,none) := by
  unfold dispatch
  split
  · rfl
  · rename_i a _
    cases h : a.book.lookup q.id <;> simp [target,h,old]

def priced (p : Pool n) (a : Archive n) (paid : List Nat) (o : Row n) (i : Nat) :=
  market p a.epoch a.book paid o i

theorem selected (f : Family p xs) (rows : Faithful xs read) (mem : a ∈ xs)
    (hit : target a.book paid q.id = some (o,i)) :
    let m := priced p a paid o i
    dispatch entry p xs read s paid q = (call entry m o.slot q.attempt,
      settleAt m s o.slot q.attempt) := by
  have here := (routed (id := q.id) f).mpr
    ⟨mem,by rw [(AuctionEpoch.selected hit).1]; simp⟩
  obtain ⟨_,_,_,_,_,_,book,_⟩ := f.closed mem
  simp only [dispatch,here,hit]
  exact AuctionScan.payment book (rows a mem _) hit _ _ _ _

/-- This includes a declined second transfer after an admitted first one. -/
theorem rollback (f : Family p xs) (rows : Faithful xs read)
    (failed : dispatch entry p xs read s paid q = (x,none)) :
    Ledger.commit x.inv.auth s x.inv.ops = s ∧ ∀ tail, log s (x :: tail) = log s tail := by
  cases hr : route q.id xs with
  | none =>
    simp only [dispatch,hr,Prod.mk.injEq] at failed
    rw [← failed.1]
    exact ⟨rfl,fun _ => rfl⟩
  | some a =>
    cases hit : target a.book paid q.id with
    | none =>
      simp only [dispatch,hr,hit,Prod.mk.injEq] at failed
      rw [← failed.1]
      exact ⟨rfl,fun _ => rfl⟩
    | some pair =>
      obtain ⟨o,i⟩ := pair
      rw [selected f rows ((routed f).mp hr).1 hit] at failed
      obtain ⟨eq,refused⟩ := Prod.mk.inj failed
      have step := AuctionJournal.step entry (priced p a paid o i) s o.slot q.attempt
      rw [refused] at step
      rw [← eq]
      exact step

theorem paidBy (f : Family p xs) (rows : Faithful xs read)
    (ok : dispatch entry p xs read s paid q = (x,some (r,t))) :
    ∃ a ∈ xs, ∃ o i, target a.book paid q.id = some (o,i) ∧
      x = call entry (priced p a paid o i) o.slot q.attempt ∧
      settleAt (priced p a paid o i) s o.slot q.attempt = some (r,t) := by
  cases hr : route q.id xs with
  | none => simp [dispatch,hr] at ok
  | some a =>
    cases hit : target a.book paid q.id with
    | none => simp [dispatch,hr,hit] at ok
    | some pair =>
      obtain ⟨o,i⟩ := pair
      have mem := ((routed f).mp hr).1
      rw [selected f rows mem hit] at ok
      exact ⟨a,mem,o,i,hit,(Prod.mk.inj ok).1.symm,(Prod.mk.inj ok).2⟩

private theorem moved {auth : Ledger.Admit n} {caller owner : Fin n}
    {slot : Slot} {e : Epoch} {pre : List Slot} (pos : 0 < slot.amount)
    (ok : AuctionSettlement.Projection.settle auth s e slot pre caller owner
      p.vault p.base p.quote = some (r,t)) :
    t.balance p.base p.vault + (scaled e (due e pre slot)).1 = s.balance p.base p.vault ∧
    t.balance p.quote p.vault + (scaled e (due e pre slot)).2 = s.balance p.quote p.vault := by
  obtain ⟨_,_,_,live,_,⟨_,_,payment⟩,_⟩ := AuctionSettlement.settlement pos p.distinct ok
  cases bid : slot.bid with
  | true =>
    simp only [bid,ite_true] at payment
    obtain ⟨_,_,refund,_,base,quote⟩ := payment
    simp only [due,live,bid,ite_true,scaled,← refund,Nat.add_sub_cancel]
    exact ⟨base.1,quote.1⟩
  | false =>
    simp only [bid,Bool.false_eq_true,ite_false] at payment
    obtain ⟨_,_,refund,_,quote,base⟩ := payment
    simp only [due,live,bid,ite_true,Bool.false_eq_true,ite_false,scaled,← refund,Nat.add_sub_cancel]
    exact ⟨base.1,quote.1⟩

/-- One successful settlement consumes exactly this order's share.
    Its owner receives a complete journal block even if the order is a refund. -/
theorem advance (safe : Safe p origin xs s paid) (rows : Faithful xs read)
    (ok : dispatch entry p xs read s paid q = (x,some (r,t))) :
    Safe p origin xs t (q.id :: paid) ∧ AuctionEpoch.Protected p s t ∧
    Ledger.commit x.inv.auth s x.inv.ops = t ∧
    ∃ block : List (SignedHistory.Row n), block.length ∈ [1,2] ∧
      (∀ tail, log s (x :: tail) = block ++ log t tail) ∧
      ∀ row ∈ block, ∃ a ∈ xs, AuctionEpoch.Entitled entry p a.epoch a.book (q.id :: paid) q row := by
  obtain ⟨a,mem,o,i,hit,rfl,settled⟩ := paidBy safe.family rows ok
  obtain ⟨_,_,_,_,_,_,book,_⟩ := safe.family.closed mem
  obtain ⟨lookup,active,fresh⟩ := AuctionEpoch.selected hit
  obtain ⟨key,bound,pos,_⟩ := AuctionEpoch.position book hit
  let m := priced p a paid o i
  have step := AuctionJournal.step entry m s o.slot q.attempt
  rw [settled] at step
  obtain ⟨rfl,movedLedger,written⟩ := step
  have posted : AuctionEpoch.Posted entry p a.epoch a.book s paid [q] t (q.id :: paid)
      (AuctionJournal.rows entry m o.slot q.attempt ++ []) := .pay hit settled .done
  obtain ⟨_,owner,vault,_,_,effects,_⟩ := AuctionSettlement.settlement pos p.distinct settled
  refine ⟨?_,AuctionEpoch.protectedWallets book posted,movedLedger,_,AuctionJournal.count entry m
    q.attempt pos,written,?_⟩
  · refine ⟨safe.family,List.nodup_cons.mpr ⟨fresh,safe.unique⟩,?_,?_,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | prior
      · exact ⟨a,mem,by rw [lookup]; simp⟩
      exact safe.known k prior
    · have change := (moved (p := p) pos settled).1
      change t.balance p.base p.vault + (claim a paid o i).1 = s.balance p.base p.vault at change
      rw [safe.base,debit safe.family mem hit,plus] at change
      dsimp only at change
      omega
    · have change := (moved (p := p) pos settled).2
      change t.balance p.quote p.vault + (claim a paid o i).2 = s.balance p.quote p.vault at change
      rw [safe.quote,debit safe.family mem hit,plus] at change
      dsimp only at change
      omega
    · rw [← movedLedger]
      unfold Ledger.commit
      cases ran : Ledger.run q.attempt.auth s (call entry m o.slot q.attempt).inv.ops with
      | none => exact safe.unlisted
      | some u => exact moves safe.unlisted (fun _ h => AuctionJournal.onlyTransfer h) ran
  · intro row seen
    exact ⟨a,mem,o,i,paid,s,t,List.mem_cons_self,lookup,key,bound,active,owner.symm,
      vault.symm,settled,effects,seen⟩

/-- Keep a public call for each request. Only admission appends a paid ID. -/
def run (entry : Entry) (p : Pool n) (xs : List (Archive n)) (read : Read n)
    (s : State n) (paid : List Nat) : List (Request n) → Result n
  | [] => ⟨s,paid,[]⟩
  | q :: rest =>
    let (x,answer) := dispatch entry p xs read s paid q
    match answer with
    | none => AuctionEpoch.prepend x (run entry p xs read s paid rest)
    | some (_,t) => AuctionEpoch.prepend x (run entry p xs read t (q.id :: paid) rest)

variable {qs : List (Request n)}

structure Report (entry : Entry) (p : Pool n) (origin : State n) (xs : List (Archive n))
    (s : State n) (paid : List Nat) (qs : List (Request n)) (y : Result n) : Prop where
  safe : Safe p origin xs y.ledger y.paid
  retained : ∀ id ∈ paid, id ∈ y.paid
  wallets : AuctionEpoch.Protected p s y.ledger
  executed : AssetTrace.execute s (y.calls.map Call.inv) = y.ledger
  lower : y.paid.length ≤ paid.length + (log s y.calls).length
  upper : (log s y.calls).length + 2 * paid.length ≤ 2 * y.paid.length
  entitled : ∀ row ∈ log s y.calls, ∃ q ∈ qs, ∃ a ∈ xs,
    AuctionEpoch.Entitled entry p a.epoch a.book y.paid q row
  requested : ∀ id ∈ y.paid, id ∉ paid → ∃ q ∈ qs, q.id = id ∧
    ∃ row ∈ log s y.calls, ∃ a ∈ xs, AuctionEpoch.Entitled entry p a.epoch a.book y.paid q row

theorem journal (safe : Safe p origin xs s paid) (rows : Faithful xs read)
    (entry : Entry) (qs : List (Request n)) :
    Report entry p origin xs s paid qs (run entry p xs read s paid qs) := by
  induction qs generalizing s paid with
  | nil =>
    exact ⟨safe,fun _ h => h,⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,fun _ _ _ => Nat.le_refl _⟩,
      rfl,by simp [run,log],by simp [run,log],by simp [run,log],fun _ h no => (no h).elim⟩
  | cons q qs ih =>
    cases answer : dispatch entry p xs read s paid q with
    | mk x z =>
      cases z with
      | none =>
        obtain ⟨no,empty⟩ := rollback safe.family rows answer
        have later := ih safe
        simp only [run,answer,AuctionEpoch.prepend]
        refine ⟨later.safe,later.retained,later.wallets,?_,?_,?_,?_,?_⟩
        · rw [List.map_cons,AssetTrace.execute,no]
          exact later.executed
        · rw [empty]; exact later.lower
        · rw [empty]; exact later.upper
        · rw [empty]
          intro row h
          obtain ⟨z,hz,rest⟩ := later.entitled row h
          exact ⟨z,List.mem_cons_of_mem _ hz,rest⟩
        · rw [empty]
          intro k h fresh
          obtain ⟨z,hz,rest⟩ := later.requested k h fresh
          exact ⟨z,List.mem_cons_of_mem _ hz,rest⟩
      | some pair =>
        obtain ⟨r,t⟩ := pair
        obtain ⟨next,wallets,commit,block,size,written,proof⟩ := advance safe rows answer
        have later := ih next
        simp only [run,answer,AuctionEpoch.prepend]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at size
        refine ⟨later.safe,fun k h => later.retained k (List.mem_cons_of_mem _ h),?_,?_,?_,?_,?_,?_⟩
        · exact ⟨⟨fun asset => (later.wallets.1.1 asset).trans (wallets.1.1 asset),
            fun asset b q => (later.wallets.1.2 asset b q).trans (wallets.1.2 asset b q)⟩,
            fun asset u h => Nat.le_trans (wallets.2 asset u h) (later.wallets.2 asset u h)⟩
        · rw [List.map_cons,AssetTrace.execute,commit]
          exact later.executed
        · rw [written,List.length_append]
          dsimp only
          have h := later.lower
          rw [List.length_cons] at h
          omega
        · rw [written,List.length_append]
          dsimp only
          have h := later.upper
          rw [List.length_cons] at h
          omega
        · rw [written]
          intro row h
          rcases List.mem_append.mp h with head | rest
          · obtain ⟨a,mem,o,i,ps,u,v,_,details⟩ := proof row head
            exact ⟨q,List.mem_cons_self,a,mem,o,i,ps,u,v,later.retained _ List.mem_cons_self,details⟩
          obtain ⟨z,hz,details⟩ := later.entitled row rest
          exact ⟨z,List.mem_cons_of_mem _ hz,details⟩
        · rw [written]
          intro k h fresh
          by_cases same : k = q.id
          · obtain ⟨row,seen⟩ := List.exists_mem_of_ne_nil block (by intro eq; simp [eq] at size)
            obtain ⟨a,mem,o,i,ps,u,v,_,details⟩ := proof row seen
            exact ⟨q,List.mem_cons_self,same.symm,row,List.mem_append.mpr (.inl seen),a,mem,
              o,i,ps,u,v,later.retained _ List.mem_cons_self,details⟩
          obtain ⟨z,hz,eq,row,writtenLater,rest⟩ :=
            later.requested k h (by simp [fresh,same])
          exact ⟨z,List.mem_cons_of_mem _ hz,eq,row,List.mem_append.mpr (.inr writtenLater),rest⟩

open AuctionSettlement.Projection (leg transfers receipt settle fill)

private theorem admitted {x y : Nat} {u v : Ledger.Asset}
    (safe : Safe p origin xs s paid) (grant : Grants p q) (diff : u ≠ v)
    (left : u = p.base ∨ u = p.quote) (right : v = p.base ∨ v = p.quote)
    (first : origin.balance u p.vault + x ≤ s.balance u p.vault)
    (second : origin.balance v p.vault + y ≤ s.balance v p.vault) :
    ∃ t, Ledger.run q.attempt.auth s (leg p.vault q.attempt.caller u x ++
      leg p.vault q.attempt.caller v y) = some t := by
  have one {key amt : Nat} (pair : key = p.base ∨ key = p.quote)
      (enough : origin.balance key p.vault + amt ≤ s.balance key p.vault)
      (w : State n) (same : w.policy key = s.policy key) (bal : w.balance key = s.balance key) :
      ∃ t, Ledger.run q.attempt.auth w (leg p.vault q.attempt.caller key amt) = some t := by
    by_cases pos : 0 < amt
    · have live : s.policy key ≠ .absent := by
        intro gone
        rw [safe.unlisted key gone] at enough
        omega
      have fits : amt ≤ s.balance key p.vault := by omega
      simp [leg,pos,Ledger.run,Ledger.step,Ledger.allowed,same,bal,live,fits,
        grant w key amt pair pos]
    · exact ⟨w,by simp [leg,pos,Ledger.run]⟩
  by_cases pos : 0 < x
  · obtain ⟨w,ran⟩ := one left first s rfl rfl
    simp only [leg,ite_eq_left pos,Ledger.run,Option.bind_eq_some_iff] at ran
    obtain ⟨w,move,eq⟩ := ran
    obtain ⟨policy,_,bal⟩ := Ledger.frame move v diff.symm
    obtain ⟨z,rest⟩ := one right second w policy bal
    refine ⟨z,?_⟩
    rw [leg,ite_eq_left pos,List.singleton_append,Ledger.run,move]
    exact rest
  rw [leg,ite_eq_right pos,List.nil_append]
  exact one right second s rfl rfl

private theorem succeeds (safe : Safe p origin xs s paid) (rows : Faithful xs read)
    (mem : a ∈ xs) (hit : target a.book paid q.id = some (o,i))
    (owner : q.attempt.caller = o.owner) (grant : Grants p q) :
    (dispatch entry p xs read s paid q).2 ≠ none := by
  obtain ⟨_,_,_,_,_,_,book,closed⟩ := safe.family.closed mem
  obtain ⟨lookup,live,_⟩ := AuctionEpoch.selected hit
  have away : p.vault ≠ q.attempt.caller := by
    rw [owner]
    exact (AuctionProgress.deposits book).2 _ _ _ lookup
  have valid : a.epoch.status = 2 ∧ AuctionSettlement.Bounded a.epoch := by
    rw [(AuctionClose.writes.mp closed).2.2.1]
    have opt := AuctionClose.optimal (xs := slots a.book) (AuctionBook.safe book).grid
    exact ⟨opt.1,opt.2.1⟩
  let pre := (a.book.rows.take i).map (current paid)
  have allowed := AuctionSettlement.affordable a.epoch o.slot pre valid.2
  obtain ⟨baseFunds,quoteFunds⟩ := covered safe mem hit
  have ok : ∃ t, Ledger.run q.attempt.auth s
      (transfers a.epoch o.slot (receipt o.slot (fill a.epoch o.slot pre))
        p.vault q.attempt.caller p.base p.quote) = some t := by
    cases bid : o.slot.bid
    · simp [claim,scaled,pre,due,live,bid,transfers,receipt] at baseFunds quoteFunds ⊢
      exact admitted safe grant p.distinct.symm (.inr rfl) (.inl rfl) quoteFunds baseFunds
    · simp [claim,scaled,pre,due,live,bid,transfers,receipt] at baseFunds quoteFunds ⊢
      exact admitted safe grant p.distinct (.inl rfl) (.inr rfl) baseFunds quoteFunds
  obtain ⟨t,ran⟩ := ok
  have gate := And.intro valid.1 (And.intro owner.symm (And.intro live allowed))
  unfold pre at gate ran
  rw [selected safe.family rows mem hit]
  simp only [priced,market,settleAt,settle,ite_eq_left gate,ite_eq_left (Or.inl away),
    ran,Option.map_some,ne_eq,reduceCtorEq,not_false_eq_true]

/-- An enabled owner request suffices even with arbitrary earlier
    refusals or payments from other archives. -/
theorem paidOnce (safe : Safe p origin xs s paid) (rows : Faithful xs read) (entry : Entry)
    (mem : a ∈ xs) (req : q ∈ qs) (lookup : a.book.lookup q.id = some (o,i))
    (live : o.slot.status = 1) (owner : q.attempt.caller = o.owner) (grant : Grants p q) :
    let y := run entry p xs read s paid qs
    q.id ∈ y.paid ∧ y.paid.Nodup := by
  refine ⟨?_,(journal safe rows entry qs).safe.unique⟩
  induction qs generalizing s paid with
  | nil => contradiction
  | cons z qs ih =>
    cases outcome : dispatch entry p xs read s paid z with
    | mk x result =>
      rcases List.mem_cons.mp req with same | later
      · subst z
        cases result with
        | none =>
          have old : q.id ∈ paid := by
            apply Classical.byContradiction
            intro fresh
            have hit : target a.book paid q.id = some (o,i) := by simp [target,lookup,live,fresh]
            exact succeeds (entry := entry) safe rows mem hit owner grant
              (congrArg Prod.snd outcome)
          simp only [run,outcome,AuctionEpoch.prepend]
          exact (journal safe rows entry qs).retained _ old
        | some pair =>
          obtain ⟨r,t⟩ := pair
          simp only [run,outcome,AuctionEpoch.prepend]
          exact (journal (advance safe rows outcome).1 rows entry qs).retained _ List.mem_cons_self
      · cases result with
        | none =>
          simp only [run,outcome,AuctionEpoch.prepend]
          exact ih safe later
        | some pair =>
          obtain ⟨r,t⟩ := pair
          simp only [run,outcome,AuctionEpoch.prepend]
          exact ih (advance safe rows outcome).1 later

private theorem zero {slots : List Slot} (e : Epoch) (pre : List Slot)
    (dead : ∀ o ∈ slots, o.status ≠ 1) : pending e pre slots = (0,0) := by
  induction slots generalizing pre with
  | nil => rfl
  | cons o slots ih =>
    rw [List.forall_mem_cons] at dead
    simp [pending,due,dead.1,ih _ dead.2]

def Finished (xs : List (Archive n)) (paid : List Nat) :=
  ∀ a ∈ xs, ∀ o ∈ active a paid, o.status ≠ 1

private theorem exhausted (done : Finished xs paid) : total paid xs = (0,0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail : Finished xs paid := fun b h => done b (List.mem_cons_of_mem _ h)
    simp [total,ih tail,liability,zero _ _ (done a List.mem_cons_self),scaled,plus]

/-- Only still-unpaid active orders require service. The grants are
    per request and may be interspersed with any other calls. -/
theorem complete (safe : Safe p origin xs s paid) (rows : Faithful xs read) (entry : Entry)
    (served : ∀ a ∈ xs, ∀ o ∈ a.book.rows, o.slot.status = 1 → o.id ∉ paid →
      ∃ q ∈ qs, q.id = o.id ∧ q.attempt.caller = o.owner ∧ Grants p q) :
    let y := run entry p xs read s paid qs
    y.paid.Nodup ∧ Finished xs y.paid ∧
    y.ledger.balance p.base p.vault = origin.balance p.base p.vault ∧
    y.ledger.balance p.quote p.vault = origin.balance p.quote p.vault := by
  let y := run entry p xs read s paid qs
  have report := journal safe rows entry qs
  have done : Finished xs y.paid := by
    intro a mem slot found live
    obtain ⟨o,inBook,rfl⟩ := List.mem_map.mp found
    by_cases old : o.id ∈ y.paid
    · simp [current,old] at live
    have notYet : o.id ∉ paid := fun h => old (report.retained _ h)
    have status : o.slot.status = 1 := by simpa [current,old] using live
    obtain ⟨q,hit,key,owner,grant⟩ := served a mem o inBook status notYet
    obtain ⟨_,_,_,_,_,_,book,_⟩ := safe.family.closed mem
    obtain ⟨j,index⟩ := List.mem_iff_getElem?.mp inBook
    have lookup : a.book.lookup q.id = some (o,j) := by
      rw [key]
      exact ((AuctionBook.safe book).layout.forward j o index).1
    exact old (key ▸ (paidOnce safe rows entry mem hit lookup status owner grant).1)
  refine ⟨report.safe.unique,done,?_,?_⟩
  · rw [report.safe.base,exhausted done,Nat.add_zero]
  · rw [report.safe.quote,exhausted done,Nat.add_zero]

end SoraSwap.AuctionArchives

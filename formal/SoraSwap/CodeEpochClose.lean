/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochInvoke

/-!
The checked auction image closes an epoch over several calls. Each call of
`close_epoch` or of the trigger runs the decoded words of the image on
storage, including every private call. It writes the place of the price
search or the closed epoch and its archive, and nothing else. A run of due
calls stores the optimum of the book within 65 calls.

The host model is the one of CodeEpochExec. Gas and heap are outside it. An
execution which reaches a payment has no result, so no call here moves an
asset.
-/
namespace SoraSwap.CodeEpochClose
open CodeEpochMachine CodeEpochExec CodeEpochTotals CodeEpochSearch CodeEpochRecord CodeEpochInvoke
open CodeEpochBlocks (load)
open CodeC10Policy (Loaded)
open CodeEpochNumeric (Value Scale)
open AuctionScan (Table Indexed)
open AuctionSettlement (Epoch Slot)
open AuctionClose (Pool)
open AuctionClose.Projection (Grid blank compute count)
open AuctionBook.Projection (Config Book slots nextIndex)
open AuctionTotals.Projection (Totals Record update)
open AuctionErrors.Projection (Cause encode)
open AuctionResume (Reached Calls Reason)
open AuctionResume.Projection (Progress pass totals start)

set_option maxHeartbeats 2000000

variable {x : Loaded} {now d key stop active status deadline : Nat} {m k : Memory} {t : Table}
  {codes : Nat → Nat} {g : Grid} {p q : Progress} {base_ quote_ : Bool}

def root (native : Bool) : Frame := .root (if native then .trigger else .close)

/-- One call of the image, by the trigger or by anyone. -/
def called (x : Loaded) (now d : Nat) (native : Bool) (m : Memory) : Option CodeEpochExec.Outcome :=
  exec (load x.file) now (d+5) (root native) [] m

theorem call_eq (ok : CodeEpochImage.Checked x) (native : Bool)
    (book : Auction m t codes g p key stop active status deadline base_ quote_)
    (sound : Sound t g p stop) :
    called x now d native m =
      some (answer m g key (AuctionResume.Projection.invoke t (sides codes) key stop active g p native
        status deadline now base_ quote_)) := by
  rw [called,ok.code]
  cases native
  · exact close book sound
  · exact trigger book sound

/-- The error codes of a call, in the order in which its checks run. -/
theorem call_fails (ok : CodeEpochImage.Checked x) (native : Bool) (n : Nat)
    (book : Auction m t codes g p key stop active status deadline base_ quote_)
    (sound : Sound t g p stop) :
    called x now d native m = some (.error n) ↔
      ∃ f, Reason t stop active g p native status deadline now base_ quote_ f ∧ code f = n := by
  rw [call_eq ok native book sound]
  simp only [← AuctionResume.fails (side := sides codes) (key := key)]
  cases AuctionResume.Projection.invoke t (sides codes) key stop active g p native status deadline now
    base_ quote_ <;> simp [answer]

/-! ## What a call writes -/

/-- The seven fields of the search, the six of a closed epoch and the five
archived fields of this epoch. -/
def written (key : Nat) : List Place :=
  [43,48,49,50,51,52,53,36,37,38,39,40,0].map .scalar ++ [63,68,69,70,71].map (.row · key)

theorem untouched (o : AuctionResume.Projection.Outcome) {l : Place} (other : l ∉ written key) :
    (commit m g key o).read l = m.read l ∧ (commit m g key o).coin = m.coin := by
  simp only [written,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,not_or] at other
  obtain ⟨progress,write,disable⟩ := o
  cases progress <;> cases write <;> cases disable <;> by_cases some_ : 0 < key <;>
    simp [commit,save,finished,archived,closed,Memory.write,other,some_]

/-- A searching call leaves an auction which differs only in its place. -/
theorem carried (book : Auction m t codes g p key stop active status deadline base_ quote_) :
    Auction (save m g q) t codes g q key stop active status deadline base_ quote_ := by
  obtain ⟨⟨stop_,epoch,first,name,order⟩,⟨upper,spacing,_,_,_,_,_,_,_⟩,status_,deadline_,active_,
    base,quote⟩ := book
  refine ⟨⟨?_,?_,?_,?_,fun j id named => ?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  case refine_5 =>
    obtain ⟨a,b,c,e,f⟩ := order j id named
    constructor <;> simpa [save,Memory.write]
  all_goals first | (simp [save,Memory.write]; done) | simpa [save,Memory.write]

theorem passed {read : Nat → Except Cause Totals} {size : Nat} : ∀ {n step : Nat} {p q : Progress},
    pass read g size n step p = .ok q → 0 < p.tick → p.best.first ≤ p.best.last →
      p.best.last ≤ p.tick → 0 < q.tick ∧ q.best.first ≤ q.best.last ∧ q.best.last ≤ q.tick
  | 0,_,_,_,ran,a,b,c => by
    simp only [pass,Except.ok.injEq] at ran
    subst ran; exact ⟨a,b,c⟩
  | n+1,step,p,q,ran,a,b,c => by
    rw [pass] at ran
    split at ran
    · cases ran; exact ⟨a,b,c⟩
    cases h : read p.tick with
    | error f => simp [h,Except.bind] at ran
    | ok v =>
      rw [h] at ran
      refine passed ran (by simp only; omega) ?_ ?_ <;>
        (simp only [update]; repeat' split) <;> (try simp only) <;> omega

/-! ## A run of calls -/

variable {N n : Nat} {c : Config} {b : Book N} {origin initial : Ledger.State N} {P : Pool N}

/-- The stored side codes of the book. -/
def flagged (t : Table) (id : Nat) : Nat := if (t.slot id).bid then 1 else 2

theorem flags (t : Table) : sides (flagged t) = encode t := by
  funext id
  simp only [sides,flagged,encode]
  split <;> rfl

/-- An active epoch in storage, with its search at this place. -/
abbrev Stands (m : Memory) (t : Table) (c : Config) (b : Book N) (p : Progress) : Prop :=
  Auction m t (flagged t) c.grid p c.epoch (nextIndex c b) b.active 1 c.deadline true true

/-- Storage which holds these rows, with an untouched search. -/
def stored (t : Table) (c : Config) (b : Book N) : Memory where
  coin i := if i = 0 then some c.grid.baseScale else some c.grid.quoteScale
  armed := true
  read
  | .scalar 0 => some (.integer 1)
  | .scalar 19 => some (.integer c.deadline)
  | .scalar 25 => some (.integer b.active)
  | .scalar 29 => some (.asset 1)
  | .scalar 33 => some (.asset 0)
  | .scalar 43 => some (.integer (start c.grid).tick)
  | .scalar 44 => some (.integer c.grid.upper)
  | .scalar 45 => some (.integer (nextIndex c b))
  | .scalar 46 => some (.integer c.epoch)
  | .scalar 54 => some (.integer c.grid.spacing)
  | .scalar 48 | .scalar 49 => some (.integer 0)
  | .scalar 50 | .scalar 51 | .scalar 52 | .scalar 53 => some (.qty 0)
  | .row 47 _ => t.first.map Value.integer
  | .row 73 j => (t.name j).map Value.name
  | .order 9 id => (t.storedEpoch id).map Value.integer
  | .order 18 id => some (.integer (t.slot id).status)
  | .order 20 id => some (.integer (flagged t id))
  | .order 60 id => some (.integer (t.slot id).limit)
  | .order 64 id => some (.qty ((t.slot id).amount *
      AuctionSettlement.Projection.unit (if flagged t id = 1 then c.grid.quoteScale else c.grid.baseScale)))
  | _ => none

/-- The storage assumed below exists for every accepted order history. -/
theorem stands (t : Table) (c : Config) (b : Book N) : Stands (stored t c b) t c b (start c.grid) := by
  refine ⟨⟨rfl,rfl,rfl,fun _ => rfl,fun j id _ => ⟨rfl,?_,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩,
    rfl,rfl,rfl,⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩⟩
  case refine_1 => cases h : t.storedEpoch id <;> simp [stored,h]
  all_goals simp [stored,base,start]

/-- Compiled calls from the deadline on, at any slots, by the trigger or by
anyone, which have not closed the epoch yet. -/
inductive Runs (x : Loaded) (d : Nat) (t : Table) (c : Config) (b : Book N) : Nat → Memory → Prop
  | opened {m : Memory} (book : Stands m t c b (start c.grid)) : Runs x d t c b 0 m
  | more {n now : Nat} {native : Bool} {m k : Memory} {vs : List Value}
      (before : Runs x d t c b n m) (late : c.deadline ≤ now)
      (ran : called x now d native m = some (.ok (vs,k)))
      (open_ : k.read (.scalar 0) = some (.integer 1)) : Runs x d t c b (n+1) k

/-- A run of the image is a run of the source model on the same storage. -/
theorem follows (ok : CodeEpochImage.Checked x) (history : AuctionBook.Reachable P c origin b initial)
    (indexed : Indexed t c b []) (some_ : b.active ≠ 0) (run : Runs x d t c b n m) :
    ∃ p, Stands m t c b p ∧ Sound t c.grid p (nextIndex c b) ∧ Calls t c b n p := by
  have grid := (AuctionBook.safe history).grid
  have rows_ : ∀ i, t.first = some i → i ≤ nextIndex c b := by
    intro i eq
    rw [indexed.first] at eq
    cases eq
    exact Nat.le_add_right _ _
  induction run with
  | opened book => exact ⟨_,book,⟨grid.1,grid.2.2.1,Nat.le_refl 0,Nat.zero_le _,rows_⟩,.opened⟩
  | @more n now native m k vs before late ran open_ ih =>
    obtain ⟨p,book,sound,calls⟩ := ih
    have model := (call_eq (now := now) (d := d) ok native book sound).symm.trans ran
    rw [flags] at model
    obtain ⟨_,at_,_⟩ := AuctionResume.placed history indexed some_ calls
    obtain ⟨search,final⟩ := AuctionResume.due (native := native) history indexed late some_ at_
    by_cases more : p.tick ≤ c.grid.upper
    · obtain ⟨_,q,went,_⟩ := search more
      rw [went] at model
      simp only [answer,Option.some.injEq,Except.ok.injEq,Prod.mk.injEq] at model
      obtain ⟨_,rfl⟩ := model
      refine ⟨q,carried book,?_,.more calls late went⟩
      have first := indexed.first
      simp only [AuctionResume.Projection.invoke,Nat.not_lt.mpr late,some_,more,first,ne_eq,
        not_true_eq_false,ite_false,ite_true,Bool.true_eq_false] at went
      generalize h : pass _ _ _ _ _ _ = r at went
      cases r with
      | error => simp [Except.bind] at went
      | ok r =>
        simp only [Except.bind,Except.ok.injEq,AuctionResume.Projection.Outcome.mk.injEq,
          Option.some.injEq,and_true] at went
        subst went
        obtain ⟨a,e,f⟩ := passed h sound.tick sound.best sound.seen
        exact ⟨a,sound.spacing,e,f,rows_⟩
    · have went := final (by omega)
      have two := (outcomes (by simp) went).2.1 _ _ rfl
      rw [went] at model
      simp only [answer,Option.some.injEq,Except.ok.injEq,Prod.mk.injEq] at model
      obtain ⟨_,rfl⟩ := model
      by_cases some_ : 0 < c.epoch <;> cases native <;>
        simp [commit,finished,archived,closed,Memory.write,some_,two] at open_

/-- What a due call does after any run: it never fails, and it either moves
the search on or closes the epoch with the optimum of the book. The
sixty-fifth call closes it at the latest. -/
theorem ends (ok : CodeEpochImage.Checked x) (history : AuctionBook.Reachable P c origin b initial)
    (indexed : Indexed t c b []) (some_ : b.active ≠ 0) (run : Runs x d t c b n m) :
    n ≤ 64 ∧ ∀ now ≥ c.deadline, ∀ native,
      (n < 64 ∧ ∃ q, called x now d native m = some (.ok ([.raw 0],save m c.grid q))) ∨
      called x now d native m = some (.ok ([.raw 0],commit m c.grid c.epoch
        ⟨none,some (compute c.grid (slots b),now),native⟩)) := by
  obtain ⟨p,book,sound,calls⟩ := follows ok history indexed some_ run
  obtain ⟨bound,last⟩ := AuctionResume.always history indexed some_ calls
  refine ⟨bound,fun now late native => ?_⟩
  have model := call_eq (now := now) (d := d) ok native book sound
  rw [flags] at model
  obtain ⟨_,at_,_⟩ := AuctionResume.placed history indexed some_ calls
  obtain ⟨search,final⟩ := AuctionResume.due (native := native) history indexed late some_ at_
  by_cases more : p.tick ≤ c.grid.upper
  · obtain ⟨_,q,went,_⟩ := search more
    refine .inl ⟨?_,q,by rw [model,went]; rfl⟩
    by_cases full : n = 64
    · have := (last full now late native).symm.trans went
      simp at this
    · omega
  · exact .inr (by rw [model,final (by omega)]; rfl)

/-- With at most 32 rows the thirty-third call closes it at the latest. -/
theorem ends_quickly (ok : CodeEpochImage.Checked x)
    (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (some_ : b.active ≠ 0) (few : b.rows.length ≤ 32) (run : Runs x d t c b n m) :
    n ≤ 32 ∧ (n = 32 → ∀ now ≥ c.deadline, ∀ native,
      called x now d native m = some (.ok ([.raw 0],commit m c.grid c.epoch
        ⟨none,some (compute c.grid (slots b),now),native⟩))) := by
  obtain ⟨p,book,sound,calls⟩ := follows ok history indexed some_ run
  obtain ⟨bound,last⟩ := AuctionResume.quickly history indexed some_ few calls
  refine ⟨bound,fun full now late native => ?_⟩
  have model := call_eq (now := now) (d := d) ok native book sound
  rw [flags,last full now late native] at model
  exact model

/-- An epoch without active orders closes in its first due call. -/
theorem idle (ok : CodeEpochImage.Checked x) (native : Bool)
    (book : Auction m t codes g p key stop 0 1 deadline base_ quote_) (sound : Sound t g p stop)
    (late : deadline ≤ now) :
    called x now d native m = some (.ok ([.raw 0],commit m g key ⟨none,some (blank g 0,now),native⟩)) := by
  rw [call_eq ok native book sound]
  simp [AuctionResume.Projection.invoke,Nat.not_lt.mpr late,answer]

end SoraSwap.CodeEpochClose

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapIntentHistory

/-!
Replay consecutive successful top-level swaps at one pool. Compare every
live reserve and price in physical coordinates, even beyond the visited
prefix. Carry the inventory, fee pots, active cursor and ledger forward.
There are no intervening liquidity edits, cursor moves or other calls.

Assume a sound opening market, faithful configuration (scales, fees, caps,
router and admission), resolution, request decoding, and representable
arithmetic as in SwapIntent. Authentication, ordering of observations and
message uniqueness belong to the enclosing signed receipt check.
-/
namespace SoraSwap.SwapContinuity
open SwapHistory (Market State Sound History swapped)
open SwapIntent (Venue Route Quote Corresponds Priced Settlement instructions price)
open AssetPermit (Approval Issued matchesRequest compile)
open AssetIntent (Ticket)
open BinCache (orient keysFor)
open SwapExecution (Pool)

structure Item (n : Nat) where
  name : String
  key : Nat
  request : CanonicalRequest.Request
  ops : List (Ledger.Op n)

structure Policy (n : Nat) where
  network : CanonicalRequest.Bytes
  users : MultiSigner.Directory
  sigs : List AssetABI.Signature
  ρ : AssetInstruction.Resolution n
  venue : Ticket → Venue n
  book : List (Approval n)
  market : Market n

variable {n : Nat}

def links (s : State n) (d : Venue n) :=
  if d.base then s.cache.back else s.cache.next

/-- The history model equates whole link functions. Only a finite part
    can be read. Use the running cache elsewhere and prove identical
    traversal, quotes and writes on all observable keys. -/
def directed (s : State n) (d : Venue n) : Venue n :=
  { d with pool := { d.pool with step := links s d } }

def agrees (m : Market n) (s : State n) (d : Venue n) : Bool :=
  let b := d.pool
  decide (d.asset true = m.asset true ∧ d.asset false = m.asset false ∧ d.vault = m.vault ∧
    b.ids = keysFor d.base m.live ∧ b.active = orient d.base s.cache.active ∧
    b.initial = s.cache.fallback) &&
  (BinIndex.first :: b.active :: b.ids).all (fun k => decide (b.step k = links s d k)) &&
  m.live.all fun k =>
    let r := b.read (orient d.base k)
    decide (s.cache.cache k = some r.price ∧ (s.inventory k true).reserve = r.base ∧
      (s.inventory k false).reserve = r.quoteReserve)

variable {m : Market n} {s z : State n} {d : Venue n}

structure Fresh (m : Market n) (s : State n) (d : Venue n) : Prop where
  market : Corresponds (directed s d) m s
  links : ∀ k, k = BinIndex.first ∨ k ∈ d.pool.ids ∨ k = d.pool.active →
    d.pool.step k = SwapContinuity.links s d k

theorem fresh (initial : Sound m s) (ok : agrees m s d = true) : Fresh m s d := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨base,quote,vault,ids,cursor,fallback⟩,steps⟩,bins⟩ := ok
  refine ⟨⟨?_,vault,⟨⟨ids,cursor,rfl,fallback,?_⟩,fun k hk => (bins k hk).2⟩⟩,?_⟩
  · funext side
    cases side
    · exact quote
    · exact base
  · intro k v hit
    have live := (initial.index.members k).mp (by rw [hit]; rfl)
    exact Option.some.inj ((bins k live).1.symm.trans hit)
  · intro k mem
    exact steps k (by simp only [List.mem_cons]; grind)

theorem Fresh.valid (h : Fresh m s d) (initial : Sound m s) :
    BinIndex.Valid d.pool.ids d.pool.active d.pool.step := by
  have v := SwapHistory.links initial h.market.snapshot
  refine ⟨v.cap,v.unique,v.bounded,v.cursor,fun k live => ?_⟩
  rw [h.links k live]
  exact v.links k live

theorem Fresh.walk (h : Fresh m s d) (initial : Sound m s) (count : Nat) (k : Int)
    (live : k ∈ d.pool.ids ∨ k = d.pool.active) :
    BinIndex.walk d.pool.step count k = BinIndex.walk (SwapContinuity.links s d) count k := by
  induction count generalizing k with
  | zero => rfl
  | succ count ih =>
    have move := (h.valid initial).links k (.inr live)
    rw [BinIndex.walk,BinIndex.walk,← h.links k (.inr live)]
    split
    · rfl
    · rename_i next
      rw [ih _ (.inl (move.2.1.resolve_left next))]

private theorem scanning (b : Pool) (f : Int → Int) (count : Nat) (ks : List Int) (x : Nat) :
    SwapExecution.scan {b with step := f} count ks x = SwapExecution.scan b count ks x := by
  induction count generalizing ks x with
  | zero => rfl
  | succ count ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [SwapExecution.scan,ih]
      rfl

theorem Fresh.keys (h : Fresh m s d) (initial : Sound m s) (amount : Nat) :
    SwapExecution.keys (directed s d).pool amount = SwapExecution.keys d.pool amount := by
  simp only [SwapExecution.keys,directed,BinIndex.candidates,scanning,
    h.walk initial 64 d.pool.active (.inr rfl)]
  rfl

theorem Fresh.execute (h : Fresh m s d) (initial : Sound m s) (amount minimum : Nat) (full : Bool) :
    SwapExecution.execute (directed s d).pool amount minimum full =
      SwapExecution.execute d.pool amount minimum full := by
  rw [SwapExecution.execute,SwapExecution.execute,h.keys initial]
  rfl

private theorem writing (b : Pool) (f : Int → Int) (ks : List Int) (x : Nat) :
    SwapExecution.writes {b with step := f} ks x = SwapExecution.writes b ks x := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    simp only [SwapExecution.writes,ih]
    rfl

theorem Fresh.swapped (h : Fresh m s d) (initial : Sound m s)
    (amount : Nat) (after : Ledger.State n) :
    swapped s (directed s d).pool amount after = swapped s d.pool amount after := by
  have eq : SwapExecution.posted (directed s d).pool amount = SwapExecution.posted d.pool amount := by
    rw [SwapExecution.posted,SwapExecution.posted,h.keys initial]
    exact writing _ _ _ _
  unfold SwapHistory.swapped BinCache.lastTraded SwapHistory.updated SwapFees.post
  rw [eq]
  rfl

def step (p : Policy n) (s : State n) (x : Item n) : Option (State n) := do
  let [a] := p.book.filter (matchesRequest x.key x.request) | none
  let r ← SwapIntent.route x.name
  let d := p.venue a.ticket
  if a.ticket.signature.root = x.name ∧ agrees p.market s d then
    let ops ← compile p.network p.users p.sigs p.ρ a
    let q ← price d r p.users p.ρ a.ticket
    if ops = x.ops ∧ instructions d r q = x.ops then
      let after ← Ledger.run p.market.auth s.ledger x.ops
      return swapped s d.pool q.amount after
    else none
  else none

def run (p : Policy n) (s : State n) : List (Item n) → Option (State n)
  | [] => some s
  | x :: xs => (step p s x).bind fun u => run p u xs

variable {p : Policy n} {x : Item n} {a : Approval n} {r : Route} {q : Quote n}
  {xs : List (Item n)}

structure Quoted (p : Policy n) (s : State n) (x : Item n) (a : Approval n)
    (r : Route) (q : Quote n) : Prop where
  issued : Issued p.network p.users p.sigs p.ρ p.book x.key x.request x.ops a
  entry : a.ticket.signature.root = x.name
  name : x.name = r.name
  current : agrees p.market s (p.venue a.ticket)
  quote : price (p.venue a.ticket) r p.users p.ρ a.ticket = some q
  ordered : instructions (p.venue a.ticket) r q = x.ops

theorem step_iff :
    step p s x = some z ↔ ∃ a r q, Quoted p s x a r q ∧
      Ledger.run p.market.auth s.ledger x.ops = some z.ledger ∧
      z = swapped s (p.venue a.ticket).pool q.amount z.ledger := by
  constructor
  · unfold step
    split
    · rename_i a sole
      intro ok
      obtain ⟨r,route,ok⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at ok
      split at ok
      · rename_i pass
        obtain ⟨ops,compiled,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨q,quote,ok⟩ := Option.bind_eq_some_iff.mp ok
        split at ok
        · rename_i exactOps
          obtain ⟨after,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
          cases ok
          rw [exactOps.1] at compiled
          obtain ⟨valid,issued⟩ := AssetPermit.compile_iff.mp compiled
          have chosen := List.find?_some (show (SwapIntent.routes.find? fun i =>
            decide (i.name = x.name)) = some r from route)
          have name : r.name = x.name := of_decide_eq_true chosen
          exact ⟨a,r,q,⟨⟨sole,valid,issued⟩,pass.1,name.symm,pass.2,quote,exactOps.2⟩,ran,rfl⟩
        · contradiction
      · contradiction
    · simp
  · rintro ⟨a,r,q,h,ran,next⟩
    have name : SwapIntent.route x.name = some r := h.name.symm ▸ SwapIntent.named r
    have compiled := AssetPermit.compile_iff.mpr ⟨h.issued.valid,h.issued.issued⟩
    simp only [step,h.issued.sole,name,Option.bind_eq_bind,Option.bind_some,h.entry,
      h.current,and_self,ite_true,compiled,h.quote,h.ordered,ran]
    exact congrArg some next.symm

structure Applied (p : Policy n) (s : State n) (x : Item n) (z : State n) (a : Approval n)
    (r : Route) (q : Quote n) : Prop extends Quoted p s x a r q where
  fresh : Fresh p.market s (p.venue a.ticket)
  priced : Priced (p.venue a.ticket) r p.users p.ρ a.ticket q
  ledger : Ledger.run p.market.auth s.ledger x.ops = some z.ledger
  update : z = swapped s (p.venue a.ticket).pool q.amount z.ledger
  settled : Settlement (p.venue a.ticket) r q s.ledger z.ledger
  effects : SwapExecution.Report (p.venue a.ticket).pool q.amount q.minimum q.used q.paid r.full

theorem applied (initial : Sound p.market s) (ok : step p s x = some z) :
    ∃ a r q, Applied p s x z a r q := by
  obtain ⟨a,r,q,h,ran,update⟩ := step_iff.mp ok
  have current := fresh initial h.current
  have offer := SwapIntent.priced h.quote
  exact ⟨a,r,q,h,current,offer,ran,update,offer.settled (by rw [h.ordered,ran]),
    offer.fills (current.valid initial)⟩

theorem Applied.extend {start : State n} (h : Applied p s x z a r q)
    (initial : Sound p.market s) (history : History p.market start s) : History p.market start z := by
  have offer := h.priced
  have current : Priced (directed s (p.venue a.ticket)) r p.users p.ρ a.ticket q :=
    ⟨offer.trader,offer.side,offer.outside,offer.middle,offer.input,offer.limit,
      (h.fresh.execute initial ..).trans offer.executed,offer.debit,offer.credit⟩
  have transfer : Ledger.run p.market.auth s.ledger
      (instructions (p.venue a.ticket) r q) = some z.ledger := by rw [h.ordered,h.ledger]
  have next := current.extend h.fresh.market history transfer
  rw [h.fresh.swapped initial,← h.update] at next
  exact next

private theorem append_ledger {left right : List (Ledger.Op n)} {u v w : Ledger.State n}
    {auth : Ledger.Admit n} (first : Ledger.run auth u left = some v)
    (last : Ledger.run auth v right = some w) : Ledger.run auth u (left ++ right) = some w := by
  induction left generalizing u with
  | nil => cases first; exact last
  | cons x xs ih =>
    obtain ⟨y,one,rest⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr ⟨y,one,ih rest⟩

theorem sequence {start : State n} (initial : Sound p.market start)
    (history : History p.market start s) (ok : run p s xs = some z) :
    History p.market start z ∧
    Ledger.run p.market.auth s.ledger (xs.flatMap Item.ops) = some z.ledger := by
  induction xs generalizing s with
  | nil => cases ok; exact ⟨history,rfl⟩
  | cons x xs ih =>
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    have sound := (SwapHistory.preserved initial history).1
    obtain ⟨a,r,q,h⟩ := applied sound one
    obtain ⟨next,all⟩ := ih (h.extend sound history) rest
    exact ⟨next,append_ledger h.ledger all⟩

theorem split {left right : List (Item n)} (ok : run p s (left ++ right) = some z) :
    ∃ u, run p s left = some u ∧ run p u right = some z := by
  induction left generalizing s with
  | nil => exact ⟨_,rfl,ok⟩
  | cons x xs ih =>
    obtain ⟨y,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,first,last⟩ := ih rest
    exact ⟨u,Option.bind_eq_some_iff.mpr ⟨_,one,first⟩,last⟩

structure Checked (p : Policy n) (s : State n) (xs : List (Item n)) (z : State n) : Prop where
  history : History p.market s z
  sound : Sound p.market z
  ledger : Ledger.run p.market.auth s.ledger (xs.flatMap Item.ops) = some z.ledger
  each : ∀ left x right, xs = left ++ x :: right →
    ∃ u v a r q, run p s left = some u ∧ step p u x = some v ∧ run p v right = some z ∧
      Applied p u x v a r q

theorem verified (initial : Sound p.market s) (ok : run p s xs = some z) : Checked p s xs z := by
  obtain ⟨history,ledger⟩ := sequence initial .first ok
  refine ⟨history,(SwapHistory.preserved initial history).1,ledger,?_⟩
  rintro left x right rfl
  obtain ⟨u,before,more⟩ := split ok
  obtain ⟨v,one,after⟩ := Option.bind_eq_some_iff.mp more
  have prior := (sequence initial .first before).1
  obtain ⟨a,r,q,h⟩ := applied (SwapHistory.preserved initial prior).1 one
  exact ⟨u,v,a,r,q,before,one,after,h⟩

open SwapExecution (Write posted postBin)
open SwapArithmetic.Projection (reserveOut)

private theorem output_write {b : Pool} {amount : Nat} {w : Write}
    (unique : ((posted b amount).map Write.key).Nodup) (mem : w ∈ posted b amount)
    (s : State n) (after : Ledger.State n) :
    ((swapped s b amount after).inventory (orient b.cfg.baseInput w.key)
      (!b.cfg.baseInput)).reserve = reserveOut b.cfg (postBin b amount w.key) := by
  have twice : orient b.cfg.baseInput (orient b.cfg.baseInput w.key) = w.key := by
    cases d : b.cfg.baseInput <;> simp [orient]
  simp only [swapped,SwapHistory.updated,SwapHistory.turn,twice,SwapFees.post,postBin,
    SwapFees.once unique mem,SwapExecution.applied unique mem]
  cases dir : b.cfg.baseInput <;> simp [reserveOut,SwapFees.Allocation.write,dir]

/-- At least one live bin paid a positive amount. This rules out reuse
    of the opening reserve snapshot even if the active cursor stayed put. -/
theorem Applied.changed (h : Applied p s x z a r q) :
    let d := p.venue a.ticket
    ∃ k ∈ p.market.live, (z.inventory k (!d.base)).reserve <
      reserveOut d.pool.cfg (d.pool.read (orient d.base k)) := by
  let d := p.venue a.ticket
  have report := h.effects
  obtain ⟨_,last,_⟩ := report.cursor
  rw [report.records] at last
  obtain ⟨f,hf⟩ : ∃ f, f ∈ SwapExecution.fills d.pool q.amount := by
    cases fs : SwapExecution.fills (p.venue a.ticket).pool q.amount with
    | nil => simp [fs] at last
    | cons f _ => exact ⟨f,.head _⟩
  obtain ⟨live,_,paid,_,_,_,spent,_⟩ := report.updates f hf
  have ids : d.pool.ids = keysFor d.base p.market.live := h.fresh.market.snapshot.view.ids
  have present : orient d.base f.key ∈ p.market.live := by
    change f.key ∈ d.pool.ids at live
    rw [ids] at live
    cases dir : d.base <;> simp [dir,keysFor,orient,BinIndex.reflect] at live ⊢ <;> grind
  have mem : SwapExecution.fromFill d.pool f ∈ posted d.pool q.amount := by
    rw [report.records]; exact List.mem_map_of_mem hf
  refine ⟨orient d.base f.key,present,?_⟩
  have twice : orient d.base (orient d.base f.key) = f.key := by cases d.base <;> simp [orient]
  change (z.inventory (orient d.base f.key) (!d.base)).reserve <
    reserveOut d.pool.cfg (d.pool.read (orient d.base (orient d.base f.key)))
  rw [twice,h.update]
  calc
    _ = reserveOut d.pool.cfg (postBin d.pool q.amount f.key) :=
      output_write report.unique mem s z.ledger
    _ < _ := by rw [← spent]; exact Nat.lt_add_of_pos_right paid

theorem Applied.stale (h : Applied p s x z a r q) :
    agrees p.market z (p.venue a.ticket) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨k,live,less⟩ := h.changed
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,base,quote⟩ := ok.2 k live
  apply Nat.ne_of_lt less
  unfold Venue.base at *
  cases dir : (p.venue a.ticket).pool.cfg.baseInput <;>
    simp [reserveOut,dir] at base quote ⊢
  · exact base
  · exact quote

theorem stale_rejected (initial : Sound p.market s) (ok : step p s x = some z) :
    step p z x = none := by
  obtain ⟨a,r,q,h⟩ := applied initial ok
  cases result : step p z x with
  | none => rfl
  | some next =>
    obtain ⟨b,_,_,other,_⟩ := step_iff.mp result
    cases List.singleton_inj.mp (h.issued.sole.symm.trans other.issued.sole)
    exact False.elim (Bool.eq_false_iff.mp h.stale other.current)

end SoraSwap.SwapContinuity

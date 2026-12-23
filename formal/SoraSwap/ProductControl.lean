/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ControlResolution
import SoraSwap.PaymentControl
import SoraSwap.LiquidationControl
import SoraSwap.TwammControl

/-!
Recompute all four external controls from the same product replay as the
posted operations. A manager's event, clock and opening book are inputs.
A scan position, an order slot or a separate tick witness is not an input.
-/
namespace SoraSwap.ProductControl
open AssetIntent (Ticket)
open PostedHistory (Policy Batch lookup)
open PaymentControl (Data Program)
open PerpsPosted (authorized terms scanCheck scanned number)
open LiquidationPass.Projection (selected action)
open TwammIndexed (prepare Due)
open TwammOnline (opening)
open TwammControl (picks Filled)

variable {n : Nat}

def plain (d : Policy n) : Program n :=
  ⟨Unit,(),lookup d,fun s _ => some s,fun _ _ _ => some {}⟩

def saleData (c : SalePosted.Manager n) (t : Ticket) (b : Batch n) : Data n :=
  if b.name = SalePosted.Route.claim.name then { height := some (c.now t) } else {}

def sales (d : Policy n) (c : SalePosted.Manager n) (start : SalePosted.State n) : Program n :=
  ⟨_,start,lookup d,SalePosted.step d c,fun _ t b => some (saleData c t b)⟩

def escrowData (c : EscrowPosted.Manager n) (t : Ticket) (b : Batch n) : Option (Data n) :=
  if b.name = EscrowPosted.Route.trigger.name then do
    let e ← c.event t
    let _ ← c.identify e.1
    return { trigger := some e.1 }
  else some {}

def escrow (d : Policy n) (c : EscrowPosted.Manager n) (start : EscrowPosted.State n) : Program n :=
  ⟨_,start,lookup d,EscrowPosted.step d c,fun _ => escrowData c⟩

def scanData (c : PerpsPosted.Manager n) (s : PerpsPosted.State n) (actor : Fin n) (t : Ticket)
    (b : Batch n) (limit : Nat) (native : Bool) : Option (Data n) :=
  let now := c.now t
  if authorized c s.book actor now limit native ∧
      scanCheck (terms c s.book actor now native) s.book limit ∧
      b.ops = (scanned c s.book actor now limit native).2 then
    some { height := some now, positions := LiquidationControl.positions c s actor now limit native }
  else none

def perpsData (users : MultiSigner.Directory) (account : String → Option (Fin n))
    (c : PerpsPosted.Manager n) (s : PerpsPosted.State n) (t : Ticket)
    (b : Batch n) : Option (Data n) := do
  let actor ← account (users t.key).account
  if b.name = PerpsPosted.Route.tick.name then scanData c s actor t b c.limit true
  else if b.name = PerpsPosted.Route.liquidate.name then
    if number t "market_id" = some c.market then
      scanData c s actor t b (← number t "max_positions") false
    else none
  else some {}

def perps (d : Policy n) (c : PerpsPosted.Manager n) (start : PerpsPosted.State n) : Program n :=
  ⟨_,start,lookup d,PerpsPosted.step d c,perpsData d.users d.resolve.account c⟩

def twammData (c : TwammIndexed.Manager n) (s : TwammIndexed.State c) (t : Ticket)
    (b : Batch n) : Option (Data n) :=
  if b.name = TwammPosted.Route.tick.name then
    match prepare s (c.now t) with
    | .stopped _ => none
    | .ready p =>
      if Due s (c.now t) ∧ b.ops = p.ops then
        some { tick := some ⟨c,s⟩, picks := picks s (c.now t) p }
      else none
  else some {}

def twamm (d : Policy n) (c : TwammIndexed.Manager n) (start : TwammIndexed.State c) : Program n :=
  ⟨_,start,lookup d,TwammPosted.step d c,twammData c⟩

variable {d : Policy n} {t : Ticket} {b : Batch n} {v : Data n} {i : Nat} {op : Ledger.Op n}

def Mode (c : PerpsPosted.Manager n) (t : Ticket) (b : Batch n) (limit : Nat) (native : Bool) :=
  (b.name = PerpsPosted.Route.tick.name ∧ limit = c.limit ∧ native = true) ∨
  (b.name = PerpsPosted.Route.liquidate.name ∧ number t "market_id" = some c.market ∧
    number t "max_positions" = some limit ∧ native = false)

structure Liquidated (c : PerpsPosted.Manager n) (s : PerpsPosted.State n) (actor : Fin n)
    (t : Ticket) (b : Batch n) (limit : Nat) (native : Bool) (v : Data n)
    (i : Nat) (op : Ledger.Op n) : Prop where
  kind : Mode c t b limit native
  allowed : authorized c s.book actor (c.now t) limit native
  covered : scanCheck (terms c s.book actor (c.now t) native) s.book limit
  journal : b.ops = (scanned c s.book actor (c.now t) limit native).2
  clock : v.get "context::block_height()" i = some (.integer (c.now t))
  position :
    let m := terms c s.book actor (c.now t) native
    ∃ id : Nat, v.get "scan.position_id" i = some (.integer id) ∧
      LiquidationControl.At m (selected m s.book.table limit s.book.funds).rows i op id ∧
      id ∈ (ActivePositions.Projection.scan s.book.table limit).ids ∧ action m id = 3

structure Scheduled (c : TwammIndexed.Manager n) (s : TwammIndexed.State c)
    (t : Ticket) (b : Batch n) (v : Data n) (i : Nat) (op : Ledger.Op n) : Prop where
  route : b.name = TwammPosted.Route.tick.name
  due : Due s (c.now t)
  witness : v.tick = some ⟨c,s⟩
  order :
    let book := opening c.host s.scan (c.now t)
    ∃ p k, prepare s (c.now t) = .ready p ∧ b.ops = p.ops ∧ v.picks = picks s (c.now t) p ∧
      k ∈ TwammTick.Projection.batch book (c.now t) ∧ v.picks[i]? = some k ∧
      v.get "scan.twamm_slot" i = some (.integer k.slot) ∧ 1 ≤ k.slot ∧ k.slot ≤ 64 ∧
      TwammSlots.Projection.lookup s.slots k.slot = some k.id ∧
      ∃ w ∈ p.writes, Filled c.host c.allow book (c.now t) s.side k w (i % 4) op

theorem liquidated {c : PerpsPosted.Manager n} {s : PerpsPosted.State n} {actor : Fin n}
    {limit : Nat} {native : Bool} (mode : Mode c t b limit native)
    (ok : scanData c s actor t b limit native = some v) (hit : b.ops[i]? = some op) :
    Liquidated c s actor t b limit native v i op := by
  unfold scanData at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    cases ok
    rw [valid.2.2] at hit
    obtain ⟨id,atId,loc⟩ := LiquidationControl.scannedAt c s actor (c.now t) limit native hit
    refine ⟨mode,valid.1,valid.2.1,valid.2.2,rfl,id,?_,loc⟩
    simp [Data.get,atId]
  · contradiction

theorem perps_at {c : PerpsPosted.Manager n} {s : PerpsPosted.State n}
    (ok : perpsData d.users d.resolve.account c s t b = some v) (hit : b.ops[i]? = some op) :
    (v = {} ∧ b.name ≠ PerpsPosted.Route.tick.name ∧ b.name ≠ PerpsPosted.Route.liquidate.name) ∨
    ∃ actor limit native, d.resolve.account (d.users t.key).account = some actor ∧
      Liquidated c s actor t b limit native v i op := by
  obtain ⟨actor,who,run⟩ := Option.bind_eq_some_iff.mp ok
  split at run
  · rename_i route
    exact .inr ⟨actor,c.limit,true,who,liquidated (.inl ⟨route,rfl,rfl⟩) run hit⟩
  split at run
  · rename_i route
    split at run
    · rename_i market
      obtain ⟨limit,bound,ok⟩ := Option.bind_eq_some_iff.mp run
      exact .inr ⟨actor,limit,false,who,liquidated (.inr ⟨route,market,bound,rfl⟩) ok hit⟩
    · contradiction
  exact .inl ⟨Option.some.inj run.symm,by assumption,by assumption⟩

theorem scheduled {c : TwammIndexed.Manager n} {s : TwammIndexed.State c}
    (ok : twammData c s t b = some v) (hit : b.ops[i]? = some op) :
    (v = {} ∧ b.name ≠ TwammPosted.Route.tick.name) ∨ Scheduled c s t b v i op := by
  unfold twammData at ok
  split at ok
  · rename_i route
    split at ok
    · contradiction
    · rename_i p prepared
      split at ok
      · rename_i valid
        cases ok
        rw [valid.2] at hit
        obtain ⟨k,mem,atK,_,_,lo,hi,slot,paid⟩ := TwammControl.atIndex prepared hit
        refine .inr ⟨route,valid.1,rfl,p,k,prepared,valid.2,rfl,mem,atK,?_,lo,hi,slot,paid⟩
        change (picks s (c.now t) p)[i]?.map _ = _
        rw [atK]
        rfl
      · contradiction
  exact .inl ⟨Option.some.inj ok.symm,by assumption⟩

theorem triggered {c : EscrowPosted.Manager n} (ok : escrowData c t b = some v) :
    (v = {} ∧ b.name ≠ EscrowPosted.Route.trigger.name) ∨ (b.name = EscrowPosted.Route.trigger.name ∧
      ∃ id code, c.event t = some (c.name id,code) ∧ c.identify (c.name id) = some id ∧
        v = { trigger := some (c.name id) }) := by
  unfold escrowData at ok
  split at ok
  · rename_i route
    obtain ⟨⟨name,code⟩,event,id,found,eq⟩ :=
      (by simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using ok)
    cases eq
    exact .inr ⟨route,id,code,by rw [c.inverse _ _ found]; exact event,
      by rw [c.inverse _ _ found]; exact found,by rw [c.inverse _ _ found]⟩
  exact .inl ⟨Option.some.inj ok.symm,by assumption⟩

end SoraSwap.ProductControl

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermit
import SoraSwap.AssetSignatures
import SoraSwap.SwapHistory

/-!
Recompute a swap quote from the proposed request and an independently
supplied directed pool snapshot. A user may require this additional check
on an approval book before using it in the native receipt checker.
-/
namespace SoraSwap.SwapIntent
open AssetPermit (Approval Issued)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open CanonicalRequest (Bytes Request)
open MultiSigner (Directory)
open AssetABI (Signature)
open Ledger (Op)

inductive Route
  | pool | poolBase | poolQuote | router | routerBase | routerQuote
  deriving DecidableEq

def Route.name : Route → String
  | .pool => "dlmm.dlmm_pool.swap_exact_in"
  | .poolBase => "dlmm.dlmm_pool.swap_exact_in_base"
  | .poolQuote => "dlmm.dlmm_pool.swap_exact_in_quote"
  | .router => "dlmm.dlmm_router.route_swap"
  | .routerBase => "dlmm.dlmm_router.route_exact_in_base"
  | .routerQuote => "dlmm.dlmm_router.route_exact_in_quote"

def routes : List Route := [.pool,.poolBase,.poolQuote,.routerBase,.routerQuote,.router]
def route (name : String) := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "dlmm." &&
      s.keys.contains "amount_in" && s.keys.contains "min_out" &&
      s.root != "dlmm.dlmm_pool.seed_launchpad_liquidity").map AssetABI.Signature.root =
      routes.map Route.name := by
  decide +kernel

def Route.via : Route → Bool
  | .router | .routerBase | .routerQuote => true
  | _ => false

def Route.full : Route → Bool
  | .pool => false
  | _ => true

structure Venue (n : Nat) where
  pool : SwapExecution.Pool
  asset : Bool → Ledger.Asset
  distinct : asset true ≠ asset false
  vault : Fin n
  router : Fin n

variable {n : Nat}

def Venue.base (d : Venue n) := d.pool.cfg.baseInput
def Venue.input (d : Venue n) := d.asset d.base
def Venue.output (d : Venue n) := d.asset (!d.base)

theorem Venue.different (d : Venue n) : d.input ≠ d.output := by
  unfold input output
  cases d.base
  · exact d.distinct.symm
  · exact d.distinct

def direction (d : Venue n) (ρ : Resolution n) (t : Ticket) : Route → Bool
  | .pool => decide (((t.args.lookup "input_asset").bind ρ.asset) = some d.input)
  | .router => decide (t.args.lookup "input_is_base" = some (if d.base then "1" else "0"))
  | .poolBase | .routerBase => d.base
  | .poolQuote | .routerQuote => !d.base

structure Quote (n : Nat) where
  trader : Fin n
  amount : Nat
  minimum : Nat
  used : Nat
  paid : Nat

def separate (d : Venue n) (r : Route) (i : Fin n) : Bool :=
  decide (i ≠ d.vault ∧ (r.via = true → d.router ≠ i ∧ d.router ≠ d.vault))

def price (d : Venue n) (r : Route) (users : Directory) (ρ : Resolution n)
    (t : Ticket) : Option (Quote n) := do
  let i ← ρ.account (users t.key).account
  if direction d ρ t r && separate d r i then
    let amount ← (t.args.lookup "amount_in").bind AssetNumber.quantity
    let minimum ← (t.args.lookup "min_out").bind AssetNumber.quantity
    let result ← SwapExecution.execute d.pool amount minimum r.full
    return ⟨i,amount,minimum,result.1,result.2⟩
  else none

def instructions (d : Venue n) (r : Route) (q : Quote n) : List (Op n) :=
  if r.via then
    Flows.route d.input d.output q.trader d.router d.vault q.used q.paid
  else
    IndexedSwap.transfers d.input d.output q.trader d.vault q.trader q.used q.paid

def review (network : Bytes) (users : Directory) (sigs : List Signature) (ρ : Resolution n)
    (venue : Ticket → Venue n) (a : Approval n) : Bool :=
  match route a.ticket.signature.root with
  | none => true
  | some r =>
    let d := venue a.ticket
    match price d r users ρ a.ticket, AssetPermit.compile network users sigs ρ a with
    | some q, some ops => decide (instructions d r q = ops)
    | _,_ => false

variable {network : Bytes} {users : Directory} {sigs : List Signature} {ρ : Resolution n}
  {venue : Ticket → Venue n} {a : Approval n} {book : List (Approval n)}
  {ops : List (Op n)} {r : Route} {d : Venue n} {q : Quote n}
  {t : Ticket} {k : Nat} {req : Request}

theorem checked (ok : book.all (review network users sigs ρ venue) = true)
    (issued : Issued network users sigs ρ book k req ops a)
    (name : a.ticket.signature.root = r.name) :
    ∃ q, price (venue a.ticket) r users ρ a.ticket = some q ∧
      instructions (venue a.ticket) r q = ops := by
  have pass := List.all_eq_true.mp ok a issued.record.1
  have exactOps := AssetPermit.compile_iff.mpr ⟨issued.valid,issued.issued⟩
  simp only [review,name,named,exactOps] at pass
  cases h : price (venue a.ticket) r users ρ a.ticket with
  | none => simp [h] at pass
  | some q => exact ⟨q,rfl,by simpa [h] using pass⟩


structure Priced (d : Venue n) (r : Route) (users : Directory) (ρ : Resolution n)
    (t : Ticket) (q : Quote n) : Prop where
  trader : ρ.account (users t.key).account = some q.trader
  side : direction d ρ t r = true
  outside : q.trader ≠ d.vault
  middle : r.via = true → d.router ≠ q.trader ∧ d.router ≠ d.vault
  input : t.args.lookup "amount_in" = some (AssetNumber.magnitude q.amount)
  limit : t.args.lookup "min_out" = some (AssetNumber.magnitude q.minimum)
  executed : SwapExecution.execute d.pool q.amount q.minimum r.full = some (q.used,q.paid)
  debit : 0 < q.used ∧ q.used ≤ q.amount ∧ (r.full = true → q.used = q.amount)
  credit : 0 < q.paid ∧ q.minimum ≤ q.paid

theorem priced (ok : price d r users ρ t = some q) : Priced d r users ρ t q := by
  unfold price at ok
  obtain ⟨i,trader,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · rename_i cond
    simp only [Bool.and_eq_true,separate,decide_eq_true_eq] at cond
    obtain ⟨amount,h,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨minOut,k,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨used,paid⟩,exec,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨x,amountRead,parseX⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,limitRead,parseY⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨_,_,_,_,_,_,tx⟩ := AssetNumber.quantity_exact parseX
    obtain ⟨_,_,_,_,_,_,ty⟩ := AssetNumber.quantity_exact parseY
    obtain ⟨_,_,_,pos,le,full,gt,min,_⟩ := SwapArithmetic.accepted exec
    exact ⟨trader,cond.1,cond.2.1,cond.2.2,tx.symm ▸ amountRead,ty.symm ▸ limitRead,
      exec,⟨pos,le,full⟩,gt,min⟩
  · contradiction

theorem Priced.fills (p : Priced d r users ρ t q)
    (indexed : BinIndex.Valid d.pool.ids d.pool.active d.pool.step) :
    SwapExecution.Report d.pool q.amount q.minimum q.used q.paid r.full :=
  SwapExecution.execution indexed p.executed

variable {s z : Ledger.State n} {auth : Ledger.Admit n}

structure Settlement (d : Venue n) (r : Route) (q : Quote n) (s z : Ledger.State n) : Prop where
  input : ∀ i, z.balance d.input i + (if i = q.trader then q.used else 0) =
    s.balance d.input i + (if i = d.vault then q.used else 0)
  output : ∀ i, z.balance d.output i + (if i = d.vault then q.paid else 0) =
    s.balance d.output i + (if i = q.trader then q.paid else 0)
  other : ∀ c, c ≠ d.input → c ≠ d.output → z.balance c = s.balance c
  traderPaid : z.balance d.input q.trader + q.used = s.balance d.input q.trader
  traderReceived : z.balance d.output q.trader = s.balance d.output q.trader + q.paid
  maximum : s.balance d.input q.trader ≤ z.balance d.input q.trader + q.amount
  minimum : s.balance d.output q.trader + q.minimum ≤ z.balance d.output q.trader
  full : r.full = true → z.balance d.input q.trader + q.amount = s.balance d.input q.trader
  unchanged : r.via = true → ∀ c, z.balance c d.router = s.balance c d.router

theorem Priced.settled (p : Priced d r users ρ t q)
    (ran : Ledger.run auth s (instructions d r q) = some z) : Settlement d r q s z := by
  have both :
      (∀ i, z.balance d.input i + (if i = q.trader then q.used else 0) =
        s.balance d.input i + (if i = d.vault then q.used else 0)) ∧
      (∀ i, z.balance d.output i + (if i = d.vault then q.paid else 0) =
        s.balance d.output i + (if i = q.trader then q.paid else 0)) ∧
      (∀ c, c ≠ d.input → c ≠ d.output → z.balance c = s.balance c) := by
    rw [instructions] at ran
    split at ran
    · exact Flows.route_balances d.different ran
    · obtain ⟨mid,incoming,rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,outgoing,done⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj done
      refine ⟨fun i => ?_,fun i => ?_,fun c x y => ?_⟩
      · rw [(Ledger.frame outgoing d.input d.different).2.2]
        exact ((Ledger.exact_step incoming).2.1 i).2
      · rw [← (Ledger.frame incoming d.output d.different.symm).2.2]
        exact ((Ledger.exact_step outgoing).2.1 i).2
      · rw [(Ledger.frame outgoing c y).2.2,(Ledger.frame incoming c x).2.2]
  have paid := both.1 q.trader
  have received := both.2.1 q.trader
  simp only [ite_true,ite_eq_right p.outside,Nat.add_zero] at paid received
  refine ⟨both.1,both.2.1,both.2.2,paid,received,?_,?_,?_,?_⟩
  · exact paid ▸ Nat.add_le_add_left p.debit.2.1 _
  · rw [received]
    exact Nat.add_le_add_left p.credit.2 _
  · intro full
    rw [← p.debit.2.2 full,paid]
  · intro routed
    rw [instructions,ite_eq_left routed] at ran
    exact Flows.router_flat d.different (p.middle routed).1 (p.middle routed).2 ran

theorem committed (ok : book.all (review network users sigs ρ venue) = true)
    (issued : Issued network users sigs ρ book k req ops a)
    (name : a.ticket.signature.root = r.name) (ran : Ledger.run auth s ops = some z) :
    ∃ q, Priced (venue a.ticket) r users ρ a.ticket q ∧
      instructions (venue a.ticket) r q = ops ∧ Settlement (venue a.ticket) r q s z := by
  obtain ⟨quote,okPrice,rfl⟩ := checked ok issued name
  exact ⟨quote,priced okPrice,rfl,(priced okPrice).settled ran⟩

end SoraSwap.SwapIntent

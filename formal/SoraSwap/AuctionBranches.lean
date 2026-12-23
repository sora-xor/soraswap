/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRoutes
import SoraSwap.SiteMachine
import SoraSwap.AuctionPosted

/-!
Decode the auction's exit payments. Cancellation returns the deposit.
Settlement pays the output before the refund and omits each zero leg.
The checked book supplies the order side. For a reviewed settlement the
first transfer independently identifies that side via the signed order ID.
-/
namespace SoraSwap.AuctionBranches
open AuctionPosted
open AuctionClose (Pool)
open AuctionSettlement (Epoch Slot Receipt)
open AuctionSettlement.Projection (unit transfers leg)
open AssetIntent (Ticket)
open AssetPath (Code Site Runs Rule)
open AssetInstruction (Resolution)
open AssetAlignment (align alignFrom)
open PostedHistory (Policy Batch Approved)
open Ledger (Op)

variable {n : Nat} {p : Pool n} {t : Ticket} {ρ : Resolution n}
  {ops : List (Op n)} {w : List Site} {c : Manager n} {s z : State n}
  {d : Policy n} {b : Batch n} {settling bid refund : Bool}

def method (settling : Bool) : Route := if settling then .settle else .cancel

def body (settling : Bool) : Code :=
  if settling then AssetRoutes.«batch_amm.epoch_auction.settle_order»
  else AssetRoutes.«batch_amm.epoch_auction.cancel_order»

def site (settling bid refund : Bool) : Site :=
  let ordinal :=
    if settling then
      if bid then (if refund then "1" else "0") else (if refund then "3" else "2")
    else if bid then "0" else "1"
  ⟨["batch_amm.epoch_auction.move_asset_if_needed#" ++ ordinal,(method settling).name],0,.transfer⟩

def word (settling bid : Bool) (output returned : Nat) :=
  if settling then
    (if output > 0 then [site true bid false] else []) ++
      (if returned > 0 then [site true bid true] else [])
  else [site false bid true]

def base (settling bid refund : Bool) := if settling && !refund then bid else !bid

def asset (p : Pool n) (isBase : Bool) := if isBase then p.base else p.quote

def label (p : Pool n) (settling bid : Bool) (op : Op n) : Option Site :=
  if op.asset = p.base then
    some (if settling then site true bid (!bid) else site false false true)
  else if op.asset = p.quote then
    some (if settling then site true bid bid else site false true true)
  else none

def recover (p : Pool n) (settling bid : Bool) (ops : List (Op n)) :=
  ops.mapM (label p settling bid)

def recorded (ρ : Resolution n) (t : Ticket) : Option Bool := do
  let id ← t.args.lookup "order_id"
  let some (.integer code) ← ρ.storage.amountAt t t.address "OrderSide" (.name id) 0 | none
  if code = 1 then some true else if code = 2 then some false else none

def resolve (p : Pool n) (ρ : Resolution n) (t : Ticket) (ops : List (Op n)) := do
  if t.signature.root = Route.cancel.name then recover p false false ops
  else if t.signature.root = Route.settle.name then
    if ops.isEmpty then some [] else recover p true (← recorded ρ t) ops
  else none

def field (isBase : Bool) := if isBase then "AuctionBaseAsset" else "AuctionQuoteAsset"

def certified (settling bid refund : Bool) :=
  (AssetBinding.bind AssetBindings.all (site settling bid refund)).any fun b =>
    ((AssetPrincipal.select (method settling).signature b "asset_definition").any fun
      | .scalar f .asset => decide (f.expr = field (base settling bid refund) ∧ f.before = [])
      | _ => false) &&
    (!settling || (AmountLocal.select b).any fun v => decide (v.2 = .market (.order bid refund)))

theorem bindings (settling bid refund : Bool) : certified settling bid refund = true := by
  cases settling <;> cases bid <;> cases refund <;> decide +kernel

theorem paths (settling : Bool) (w : List Site) :
    Runs (method settling).name (body settling) w ↔
      w = [] ∨ (∃ bid refund, w = [site settling bid refund]) ∨
      (settling = true ∧ ∃ bid, w = [site true bid false, site true bid true]) := by
  have all : SiteMachine.words (method settling).name (body settling) =
      if settling then
        [[site true true false,site true true true],[site true true false],[site true true true],
         [],[site true false false,site true false true],[site true false false],[site true false true]]
      else [[site false true true],[],[site false false true]] := by
    cases settling <;> decide +kernel
  rw [← SiteMachine.words_iff,all]
  cases settling <;> simp [Bool.exists_bool]
  · have eq (bid : Bool) : site false bid false = site false bid true := rfl
    simp only [eq]
    grind
  grind

theorem projected (settling bid : Bool) (x y : Nat) :
    Runs (method settling).name (body settling) (word settling bid x y) := by
  apply (paths ..).mpr
  cases settling
  · exact .inr (.inl ⟨bid,true,rfl⟩)
  simp only [word,ite_true]
  split <;> split
  · exact .inr (.inr ⟨trivial,bid,rfl⟩)
  · exact .inr (.inl ⟨bid,false,rfl⟩)
  · exact .inr (.inl ⟨bid,true,rfl⟩)
  exact .inl rfl

def Linked (p : Pool n) (ρ : Resolution n) (t : Ticket) :=
  ∀ side, ρ.storage.assetAt t.address (field side) = some (asset p side)

theorem orderSide {f : AssetFrame.Frame} {o : Op n}
    (hit : AmountLocal.evaluate ρ t f (.market (.order bid refund)) 0 o.asset =
      some (LedgerScale.amount o.action)) : recorded ρ t = some bid := by
  have value := (AmountLocal.evaluated hit).2.2.1
  simp only [AmountLocal.compute,AmountMarket.compute] at value
  split at value
  · obtain ⟨id,_,_,_,_,_,arg,seen,_⟩ := AmountMarket.order_spec value
    change MapRead.argument t "order_id" = some (.name id) at arg
    obtain ⟨_,decoded,found⟩ := Option.bind_eq_some_iff.mp arg
    have name : t.args.lookup "order_id" = some id := (AssetValues.field decoded found).2.1
    rcases AmountArithmetic.number_iff.mp seen with source|⟨_,bad⟩
    · change ρ.storage.amountAt t t.address "OrderSide" (.name id) 0 =
        some (some (.integer ((if bid then 1 else 2 : Nat) : Int))) at source
      cases bid <;> simp [recorded,name,source]
    split at bad <;> contradiction
  contradiction

theorem head {o : Op n} {i : Nat}
    (linked : Linked p ρ t) (sig : t.signature = (method settling).signature)
    (ok : alignFrom AssetBindings.all ρ t i (site settling bid refund :: w) (o :: ops) = true) :
    o.asset = asset p (base settling bid refund) ∧
    (settling = true → i = 0 → recorded ρ t = some bid) := by
  have first := (Bool.and_eq_true_iff.mp ok).1
  rw [Option.any_eq_true] at first
  obtain ⟨b,bound,checks⟩ := first
  have source := bindings settling bid refund
  simp only [certified,bound,Option.any_some,Bool.and_eq_true] at source
  obtain ⟨scalar,formula⟩ := source
  obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp checks
  constructor
  · have principal := AssetPrincipal.check_iff.mp (Bool.and_eq_true_iff.mp prior).2
    obtain ⟨src,chosen,_,hit⟩ := principal "asset_definition" (.asset o.asset)
      List.mem_cons_self (by intro h; contradiction)
    rw [sig] at chosen
    simp only [chosen,Option.any_some] at scalar
    cases src <;> try contradiction
    case scalar f k _ =>
      cases k <;> try contradiction
      simp only [decide_eq_true_eq] at scalar
      simpa [AssetPrincipal.read,AssetState.read,AssetFrame.context,AssetFrame.follow,
        scalar.1,scalar.2,linked _,AssetPrincipal.operand,eq_comm] using hit
  rintro rfl rfl
  simp only [Bool.not_true,Bool.false_or,Option.any_eq_true,decide_eq_true_eq] at formula
  obtain ⟨⟨f,k⟩,selected,rfl⟩ := formula
  exact orderSide (o := o) ((AmountBinding.check_iff.mp last).product f _ selected)

theorem one {o : Op n} (same : o.asset = asset p (base settling bid refund)) :
    label p settling bid o = some (site settling bid refund) := by
  cases settling <;> cases bid <;> cases refund <;>
    simp [same,asset,base,label,p.distinct.symm] <;> rfl

theorem aligned (linked : Linked p ρ t) (sig : t.signature = (method settling).signature)
    (run : Runs (method settling).name (body settling) w)
    (ok : align AssetBindings.all ρ t w ops = true) : resolve p ρ t ops = some w := by
  have paired := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have size := AssetAlignment.sizes paired
  have names : Route.settle.name ≠ Route.cancel.name := by decide +kernel
  rcases (paths ..).mp run with rfl|⟨bid,refund,rfl⟩|⟨rfl,bid,rfl⟩
  · have empty : ops = [] := List.length_eq_zero_iff.mp size.symm
    cases settling <;> simp [resolve,sig,method,Route.signature,names,empty,recover]
  · cases ops with
    | nil => simp at size
    | cons o ops =>
      have empty : ops = [] := List.length_eq_zero_iff.mp (Nat.succ.inj size.symm)
      subst ops
      have pair := head linked sig paired
      have tag := one pair.1
      cases settling
      · have same : label p false false o = label p false bid o := rfl
        simp [resolve,sig,method,Route.signature,recover,same,tag]
      · simp [resolve,sig,method,Route.signature,recover,names,pair.2 rfl rfl,tag]
  cases ops with
  | nil => simp at size
  | cons o ops =>
    have first := head linked sig paired
    cases ops with
    | nil => simp at size
    | cons u more =>
      have empty : more = [] := List.length_eq_zero_iff.mp (Nat.succ.inj (Nat.succ.inj size.symm))
      subst more
      have rest := head linked sig (Bool.and_eq_true_iff.mp paired).2
      simp [resolve,sig,method,Route.signature,names,first.2 rfl rfl,recover,one first.1,one rest.1]

theorem unique {other : List Site} (linked : Linked p ρ t)
    (sig : t.signature = (method settling).signature)
    (run : Runs (method settling).name (body settling) w)
    (ok : align AssetBindings.all ρ t w ops = true)
    (more : Runs (method settling).name (body settling) other)
    (good : align AssetBindings.all ρ t other ops = true) : w = other :=
  Option.some.inj ((aligned linked sig run ok).symm.trans (aligned linked sig more good))

def payments (p : Pool n) (actor : Fin n) (bid : Bool) (x y : Nat) :=
  leg p.vault actor (asset p bid) x ++ leg p.vault actor (asset p (!bid)) y

def output (e : Epoch) (bid : Bool) (a : Receipt) :=
  if bid then a.baseOut * unit e.baseScale else a.quoteOut * unit e.quoteScale

def returned (e : Epoch) (bid : Bool) (a : Receipt) :=
  if bid then a.quoteRefund * unit e.quoteScale else a.baseRefund * unit e.baseScale

theorem scaled (p : Pool n) (actor : Fin n) (e : Epoch) (o : Slot) (a : Receipt) :
    transfers e o a p.vault actor p.base p.quote =
      payments p actor o.bid (output e o.bid a) (returned e o.bid a) := by
  cases side : o.bid <;> simp [transfers,side,payments,asset,output,returned]

def Exact (p : Pool n) (actor : Fin n) (settling bid : Bool) (x y : Nat) (ops : List (Op n)) :=
  0 < x + y ∧ (settling = false → x = 0) ∧ ops = payments p actor bid x y ∧
  recover p settling bid ops = some (word settling bid x y) ∧
  Runs (method settling).name (body settling) (word settling bid x y)

theorem decode (p : Pool n) (actor : Fin n) (settling bid : Bool) (x y : Nat)
    (pos : 0 < x + y) (cancel : settling = false → x = 0) :
    Exact p actor settling bid x y (payments p actor bid x y) := by
  refine ⟨pos,cancel,rfl,?_,projected ..⟩
  cases settling
  · have zero := cancel rfl
    have paid : y > 0 := by omega
    cases bid <;> simp [recover,payments,leg,asset,label,word,zero,paid,p.distinct.symm]
  cases bid <;> by_cases hx : x > 0 <;> by_cases hy : y > 0 <;>
    simp [recover,payments,leg,asset,label,word,hx,hy,p.distinct.symm]

theorem widths {actor : Fin n} {x y : Nat} (ok : Exact p actor settling bid x y ops) :
    ops.length ∈ [1,2] ∧ (ops.length = 1 ↔ x = 0 ∨ y = 0) ∧
    (ops.length = 2 ↔ 0 < x ∧ 0 < y) ∧ (settling = false → ops.length = 1) := by
  obtain ⟨positive,cancel,paid,_⟩ := ok
  rw [paid]
  by_cases hx : x > 0 <;> by_cases hy : y > 0 <;>
    simp [payments,leg,hx,hy] <;> grind

def FromOrder (c : Manager n) (s : State n) (actor : Fin n) (id : Nat)
    (settling bid : Bool) (x y : Nat) : Prop :=
  if settling then
    ∃ xs a o j, c.phase = .closed xs ∧ AuctionArchives.route id xs = some a ∧
      AuctionEpoch.target a.book s.paid id = some (o,j) ∧ o.owner = actor ∧ o.slot.bid = bid ∧
      x = output a.epoch bid (payout a s.paid o j) ∧ y = returned a.epoch bid (payout a s.paid o j)
  else
    ∃ cfg paused o j, c.phase = .active cfg paused ∧ s.book.lookup id = some (o,j) ∧
      o.owner = actor ∧ o.slot.bid = bid ∧ x = 0 ∧ y = o.slot.amount * scale cfg bid

theorem prepared {actor : Fin n} {id slot : Nat} {pl : Plan n} (initial : Ready c s)
    (ok : prepare c s actor slot id (if settling then .settle else .cancel) = some pl) :
    ∃ bid x y, FromOrder c s actor id settling bid x y ∧ Exact c.pool actor settling bid x y pl.ops := by
  cases settling
  · cases mode : c.phase with
    | closed => simp [prepare,mode] at ok
    | active cfg paused =>
      simp only [Bool.false_eq_true,ite_false,prepare,mode] at ok
      obtain ⟨⟨o,j⟩,found,rest⟩ := Option.bind_eq_some_iff.mp ok
      split at rest
      · rename_i live
        split at rest
        · rename_i valid
          cases rest
          let y := o.slot.amount * scale cfg o.slot.bid
          have pos : 0 < y := Nat.mul_pos valid.1 (Nat.pow_pos (by decide))
          refine ⟨o.slot.bid,0,y,⟨cfg,paused,o,j,mode,found,live.1,rfl,rfl,rfl⟩,?_⟩
          have same : [transfer c.pool cfg c.pool.vault actor o.slot] =
              payments c.pool actor o.slot.bid 0 y := by
            simp only [payments,leg,ite_eq_left pos]
            cases h : o.slot.bid <;> simp [asset,transfer,h,y,scale]
          exact same.symm ▸ decode c.pool actor false o.slot.bid 0 y (by omega) (fun _ => rfl)
        contradiction
      contradiction
  cases mode : c.phase with
  | active => simp [prepare,mode] at ok
  | closed xs =>
    simp only [ite_true,prepare,mode] at ok
    obtain ⟨a,routed,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨o,j⟩,found,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i live
      split at rest
      · cases rest
        have safe := initial.2
        rw [mode] at safe
        change AuctionArchives.Safe c.pool c.origin xs s.ledger s.paid at safe
        obtain ⟨mem,_⟩ := (AuctionArchives.routed safe.family).mp routed
        obtain ⟨_,_,_,_,_,_,trace,_⟩ := safe.family.closed mem
        obtain ⟨_,_,pos,_⟩ := AuctionEpoch.position trace found
        let y := payout a s.paid o j
        have paid : (transfers a.epoch o.slot y c.pool.vault actor c.pool.base c.pool.quote).isEmpty =
            false := AuctionSettlement.payment_required a.epoch o.slot _ pos _ _ _ _
        rw [scaled c.pool actor] at paid
        have someLeg : 0 < output a.epoch o.slot.bid y + returned a.epoch o.slot.bid y := by
          unfold payments leg at paid
          split at paid <;> split at paid <;> first | omega | contradiction
        refine ⟨o.slot.bid,_,_,⟨xs,a,o,j,mode,routed,found,live.2.1,rfl,rfl,rfl⟩,?_⟩
        dsimp only
        rw [scaled c.pool actor]
        exact decode _ _ _ _ _ _ someLeg (by intro h; contradiction)
      contradiction
    contradiction

theorem posted (initial : Ready c s) (root : b.name = (method settling).name)
    (ok : step d c s b = some z) :
    ∃ a actor id bid x y, Approved d b a ∧ a.ticket.address = c.address ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧ Local c a.ticket id ∧
      FromOrder c s actor id settling bid x y ∧ Exact c.pool actor settling bid x y b.ops := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp only [root,named,Option.bind_eq_bind,Option.bind_some] at rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨id,i⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨pl,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨key,valid⟩ := fields input
  have eq : i = (if settling then .settle else .cancel) := by
    cases settling <;> cases i <;> first | rfl | contradiction
  rw [eq] at prep
  split at rest
  · rename_i guard
    obtain ⟨bid,x,y,selected,decoded⟩ := prepared initial prep
    exact ⟨a,actor,id,bid,x,y,PostedHistory.lookup_iff.mp look,guard.1,who,key,selected,
      guard.2.2.2.symm ▸ decoded⟩
  contradiction

theorem reviewed {table : List Rule} {sites : Ticket → List Site} {a : AssetPermit.Approval n}
    (root : b.name = (method settling).name) (approved : Approved d b a)
    (linked : Linked p d.resolve a.ticket)
    (generated : ∀ rule ∈ table, rule.entry.name = b.name → rule.body = body settling)
    (pass : d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table AssetBindings.all sites) = true) :
    resolve p d.resolve a.ticket b.ops = some (sites a.ticket) := by
  obtain ⟨_,_,_,name,issued⟩ := approved
  obtain ⟨⟨rule,mem,key,run⟩,ok⟩ := AssetAlignment.checked pass issued
  have sig := signature issued.valid.declared (name.trans root)
  rw [generated rule mem (key.trans name),key,name,root] at run
  exact aligned linked sig run ok

theorem same {x y : Nat} {actor : Fin n} (root : t.signature.root = (method settling).name)
    (ok : Exact p actor settling bid x y ops)
    (consistent : settling = true → recorded ρ t = some bid) :
    resolve p ρ t ops = some (word settling bid x y) := by
  have no : Route.settle.name ≠ Route.cancel.name := by decide +kernel
  have paid := ok.2.2.2.1
  have nonempty : ops.isEmpty = false := by
    have size := (widths ok).1
    cases ops with
    | nil => simp at size
    | cons => rfl
  cases settling with
  | false =>
    have eq : recover p false false ops = recover p false bid ops := rfl
    simp only [resolve,root,method,Bool.false_eq_true,ite_false,ite_true,eq,paid]
  | true => simp [resolve,root,method,no,nonempty,consistent rfl,paid]

/-- Only settlement needs agreement on the indexed order side. The
    first observed payment suffices even when one leg was omitted. -/
theorem recovery {table : List Rule} {sites : Ticket → List Site}
    (initial : Ready c s) (root : b.name = (method settling).name) (ok : step d c s b = some z)
    (linked : ∀ side, d.resolve.storage.assetAt c.address (field side) = some (asset c.pool side))
    (generated : ∀ rule ∈ table, rule.entry.name = b.name → rule.body = body settling)
    (pass : d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table AssetBindings.all sites) = true) :
    ∃ a actor id bid x y, Approved d b a ∧ Local c a.ticket id ∧
      FromOrder c s actor id settling bid x y ∧ Exact c.pool actor settling bid x y b.ops ∧
      ((settling = true → recorded d.resolve a.ticket = some bid) →
        sites a.ticket = word settling bid x y) := by
  obtain ⟨a,actor,id,bid,x,y,approved,addr,_,key,selected,decoded⟩ := posted initial root ok
  refine ⟨a,actor,id,bid,x,y,approved,key,selected,decoded,?_⟩
  intro side
  have hit : Linked c.pool d.resolve a.ticket := by unfold Linked; rw [addr]; exact linked
  have original := reviewed root approved hit generated pass
  obtain ⟨_,_,_,name,_⟩ := approved
  exact Option.some.inj (original.symm.trans (same (name.trans root) decoded side))

end SoraSwap.AuctionBranches

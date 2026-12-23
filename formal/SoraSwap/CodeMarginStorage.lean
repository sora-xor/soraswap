/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginPlan

/-!
Replay typed storage writes in their original order. Reads in account
arithmetic refer to the staged cells, including a newly initialized
account and any collateral or exposure change ahead of recalculation.
A link records whether the stored market equals the supplied name.
-/
namespace SoraSwap.CodeMarginStorage
open CodeMarginSelect (Frame select charge mode)
open CodeMarginMachine (Cell Recalc Result)
open CodeMarginSpec (key value score owed taken spec)
open CodeMarginDecode (Edit Raw parse changes expected writes)
open CodeMarginExecution (Proposal Change resolve write actual)
open MarginExecution (Config Account)
open Markets.Margin (S)

variable {n : Nat}

structure Market (n : Nat) where
  controller : Option (Fin n)
  asset : Option Ledger.Asset
  vault : Option (Fin n)
  weight : Option Nat
  threshold : Option Nat
  penalty : Option Nat
  deriving DecidableEq, Repr

structure Position (n : Nat) where
  owner : Option (Fin n)
  linked : Option Bool
  collateral : Option Nat
  exposure : Option Nat
  approval : Option Nat
  health : Option Nat
  liquidations : Option Nat
  deriving DecidableEq, Repr

structure Store (n : Nat) where
  market : Market n
  position : Position n
  deriving DecidableEq, Repr

def market (listed : Bool) (c : Config n) (penalty : Option Nat) : Market n :=
  if listed then ⟨some c.controller,some c.asset,some c.vault,some c.weight,some c.threshold,penalty⟩
  else ⟨none,none,none,none,none,penalty⟩

def position (linked approved : Bool) : Option (Account n) → Position n
  | none => ⟨none,none,none,none,none,none,none⟩
  | some x =>
    ⟨some x.owner,some linked,some x.collateral,some x.exposure,
     if approved then some x.approval else none,some x.healthBps,some x.liquidations⟩

def snapshot (f : Frame n) : Store n :=
  ⟨market f.listed f.market (if f.configured then some f.rate else none),
    position f.matchesMarket f.approved f.row⟩

def after (f : Frame n) (edit : Edit) (change : Change n) : Store n :=
  let s := snapshot f
  match change with
  | .register c => {s with market := market true c s.market.penalty}
  | .configure p => {s with market := {s.market with penalty := some p}}
  | .account x =>
    let linked := f.row.isNone || f.matchesMarket
    let stored := edit == .approve || f.approved
    {s with position := position linked stored (some x)}

def evaluate (col exp w : Nat) (v : Cell) : Option Nat :=
  if exp = 0 then
    if v = .lit 13 then some (10000*S) else none
  else if exp*w/S = Pricing.up (exp*w) S then
    if v = score false then some (col * 100000000 * S / (exp*w/S)) else none
  else
    if v = score true then some (col * (100000000*S) * S / (exp*w)) else none

def health (s : Store n) (v : Cell) : Option Nat := do
  let _ ← s.position.linked
  evaluate (← s.position.collateral) (← s.position.exposure) (← s.market.weight) v

def quantity (f : Frame n) (s : Store n) (v : Cell) : Option Nat := do
  if v = .qty then return f.qty
  if v = value 3 then s.position.collateral else
    guard (v = owed f.explicit f.configured)
    let exp ← s.position.exposure
    let rate := s.market.penalty.getD (500*S)
    let tick := if f.explicit then f.market.tick else 1
    return exp * (10000*S + rate) / (tick * (10000*S)) * tick

def set (f : Frame n) (s : Store n) : Cell × Cell → Option (Store n)
  | (.key 20 (.encoded 0 .market),.encoded 19 .authority) =>
    some {s with market := {s.market with controller := some f.actor}}
  | (.key 33 (.encoded 0 .market),.encoded 34 .asset) =>
    some {s with market := {s.market with asset := some f.market.asset}}
  | (.key 23 (.encoded 0 .market),.encoded 19 .vault) =>
    some {s with market := {s.market with vault := some f.market.vault}}
  | (.key 39 (.encoded 0 .market),.encoded 7 .weight) => do
    guard (0 ≤ f.risk)
    return {s with market := {s.market with weight := some f.risk.toNat}}
  | (.key 32 (.encoded 0 .market),.encoded 7 .threshold) => do
    guard (0 ≤ f.threshold)
    return {s with market := {s.market with threshold := some f.threshold.toNat}}
  | (.key 37 (.encoded 0 .market),.encoded 7 .penalty) => do
    guard (0 ≤ f.penalty)
    return {s with market := {s.market with penalty := some f.penalty.toNat}}
  | (.key 1 (.encoded 0 .id),.encoded 19 .authority) =>
    some {s with position := {s.position with owner := some f.actor}}
  | (.key 15 (.encoded 0 .id),.encoded 0 .market) =>
    some {s with position := {s.position with linked := some true}}
  | (.key 18 (.encoded 0 .id),.encoded 4 .qty) =>
    some {s with position := {s.position with approval := some f.qty}}
  | (.key 3 (.encoded 0 .id),.encoded 4 (.lit 12)) =>
    some {s with position := {s.position with collateral := some 0}}
  | (.key 3 (.encoded 0 .id),.encoded 4 (.addQ (.field (.key 3 (.encoded 0 .id))) .qty)) => do
    let col ← s.position.collateral
    return {s with position := {s.position with collateral := some (col + f.qty)}}
  | (.key 3 (.encoded 0 .id),.encoded 4 (.subQ (.field (.key 3 (.encoded 0 .id))) v)) => do
    let col ← s.position.collateral
    let q ← quantity f s v
    guard (q ≤ col)
    return {s with position := {s.position with collateral := some (col - q)}}
  | (.key 5 (.encoded 0 .id),.encoded 4 (.lit 12)) =>
    some {s with position := {s.position with exposure := some 0}}
  | (.key 5 (.encoded 0 .id),.encoded 4 (.addQ (.field (.key 5 (.encoded 0 .id))) .qty)) => do
    let exp ← s.position.exposure
    return {s with position := {s.position with exposure := some (exp + f.qty)}}
  | (.key 5 (.encoded 0 .id),.encoded 4 (.subQ (.field (.key 5 (.encoded 0 .id))) .qty)) => do
    let exp ← s.position.exposure
    guard (f.qty ≤ exp)
    return {s with position := {s.position with exposure := some (exp - f.qty)}}
  | (.key 6 (.encoded 0 .id),.encoded 7 v) => do
    let result ← health s v
    return {s with position := {s.position with health := some result}}
  | (.key 8 (.encoded 0 .id),.encoded 9 (.lit 11)) =>
    some {s with position := {s.position with liquidations := some 0}}
  | (.key 8 (.encoded 0 .id),.encoded 9 (.addI (.field (.key 8 (.encoded 0 .id))) (.lit 2))) => do
    let count ← s.position.liquidations
    return {s with position := {s.position with liquidations := some (count+1)}}
  | _ => none

def store (f : Frame n) (pairs : List (Cell × Cell)) :=
  pairs.foldlM (set f) (snapshot f)

variable {f : Frame n} {e : Edit} {c : Change n} {raw : Raw} {p : Proposal n}

theorem scoreRead (col exp w : Nat) :
    evaluate col exp w (CodeMarginSpec.rating (mode exp w)) =
      some (CodeMarginExecution.rating col exp w (mode exp w)) := by
  unfold evaluate mode CodeMarginSelect.shifted
  by_cases zero : exp = 0
  · simp [zero,CodeMarginSpec.rating,CodeMarginExecution.rating]
  · by_cases exact : exp*w/S = Pricing.up (exp*w) S <;>
      simp [zero,exact,CodeMarginSpec.rating,CodeMarginExecution.rating]

theorem ordered {result : Result} (ok : parse result = some raw) :
    writes result.log = changes raw.edit := by
  unfold parse at ok
  split at ok
  · obtain ⟨edit,found,out⟩ := Option.bind_eq_some_iff.mp ok
    have hit := List.find?_some found
    have eq := (eq_of_beq hit).symm
    split at out <;> cases out <;> exact eq
  · contradiction

def Canonical (f : Frame n) :=
  (f.method = .withdraw → f.listed = true) ∧
  (f.method = .liquidate → f.listed = true ∧
    (f.configured = false → f.rate = 500*S) ∧ (f.explicit = false → f.market.tick = 1))

def Fits (f : Frame n) : Edit → Prop
  | .register => 0 ≤ f.risk ∧ 0 ≤ f.threshold
  | .configure => 0 ≤ f.penalty
  | .approve => True
  | .deposit fresh r => f.listed = true ∧ fresh = f.row.isNone ∧
      r = mode ((f.row.map Account.exposure).getD 0) f.market.weight
  | .withdraw r => f.listed = true ∧ ∀ x, f.row = some x →
      f.qty ≤ x.collateral ∧ r = mode x.exposure f.market.weight
  | .lock r => f.listed = true ∧ ∀ x, f.row = some x →
      r = mode (x.exposure + f.qty) f.market.weight
  | .release r => f.listed = true ∧ ∀ x, f.row = some x →
      f.qty ≤ x.exposure ∧ r = mode (x.exposure - f.qty) f.market.weight
  | .liquidate v => f.listed = true ∧
      (f.configured = false → f.rate = 500*S) ∧ (f.explicit = false → f.market.tick = 1) ∧
      ∀ x, f.row = some x → v = taken f.explicit f.configured
        (decide (charge x.exposure f.rate f.market.tick > x.collateral))

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem selected (canonical : Canonical f) (hit : expected (select f) = some raw) :
    Fits f raw.edit := by
  cases method : f.method <;> simp only [select,method] at hit
  case register =>
    unfold CodeMarginSelect.register at hit
    split at hit
    · contradiction
    split at hit
    · contradiction
    split at hit
    · contradiction
    split at hit
    · contradiction
    split at hit
    · contradiction
    cases hit
    exact ⟨by omega,by omega⟩
  case configure =>
    unfold CodeMarginSelect.configure at hit
    repeat' first | contradiction | split at hit
    cases hit
    show 0 ≤ f.penalty
    omega
  case deposit =>
    unfold CodeMarginSelect.deposit at hit
    split at hit
    · contradiction
    rename_i listed
    simp at listed
    split at hit
    · contradiction
    cases row : f.row with
    | none =>
      simp only [row] at hit
      split at hit
      · contradiction
      cases hit
      exact ⟨listed,by simp [row],by simp [row,mode]⟩
    | some x =>
      simp only [row] at hit
      repeat' first | contradiction | split at hit
      cases hit
      exact ⟨listed,by simp [row],by simp [row]⟩
  case withdraw =>
    unfold CodeMarginSelect.withdraw at hit
    cases row : f.row with
    | none => simp [row,expected] at hit
    | some x =>
      simp only [row] at hit
      repeat' first | contradiction | split at hit
      cases pass : decide (MarginExecution.Projection.recalc
        (x.collateral - f.qty) x.exposure f.market.weight ≥ f.market.threshold) <;>
        rw [pass] at hit <;> cases hit
      exact ⟨canonical.1 method,fun y old => by cases Option.some.inj (old.symm.trans row); exact ⟨by omega,rfl⟩⟩
  case approve =>
    unfold CodeMarginSelect.approve at hit
    repeat' first | contradiction | split at hit
    cases hit
    trivial
  case lock =>
    unfold CodeMarginSelect.lock at hit
    split at hit
    · contradiction
    rename_i listed
    simp at listed
    repeat' first | contradiction | split at hit
    rename_i x old _ _ _
    cases hit
    refine ⟨listed,fun y seen => ?_⟩
    cases Option.some.inj (seen.symm.trans old)
    simp only [mode,ite_eq_right (show x.exposure + f.qty ≠ 0 by omega)]
  case release =>
    unfold CodeMarginSelect.release at hit
    split at hit
    · contradiction
    rename_i listed
    simp at listed
    repeat' first | contradiction | split at hit
    rename_i x old _ _ _
    cases hit
    refine ⟨listed,fun y seen => ?_⟩
    cases Option.some.inj (seen.symm.trans old)
    exact ⟨by omega,rfl⟩
  case liquidate =>
    unfold CodeMarginSelect.liquidate at hit
    repeat' first | contradiction | split at hit
    rename_i x old _ _
    cases hit
    obtain ⟨listed,rate,tick⟩ := canonical.2 method
    refine ⟨listed,rate,tick,fun y seen => ?_⟩
    cases Option.some.inj (seen.symm.trans old)
    rfl
  all_goals contradiction

private theorem registerWrites (guarded : Fits f .register)
    (result : write f .register = some c) :
    store f (changes .register) = some (after f .register c) := by
  cases result
  obtain ⟨risk,threshold⟩ := guarded
  simp [store,changes,CodeMarginDecode.pair,key,set,guard,risk,threshold,after,market]

private theorem configureWrites (guarded : Fits f .configure)
    (result : write f .configure = some c) :
    store f (changes .configure) = some (after f .configure c) := by
  cases result
  simp [store,changes,CodeMarginDecode.pair,key,set,guard,show 0 ≤ f.penalty from guarded,after]

private theorem approveWrites (_guarded : Fits f .approve)
    (result : write f .approve = some c) :
    store f (changes .approve) = some (after f .approve c) := by
  cases row : f.row with
  | none => simp [write,row] at result
  | some x =>
    simp only [write,row] at result
    cases result
    simp only [store,after,snapshot,row,position]
    rfl

private theorem depositWrites (fresh : Bool) (r : Recalc) (guarded : Fits f (.deposit fresh r))
    (result : write f (.deposit fresh r) = some c) :
    store f (changes (.deposit fresh r)) = some (after f (.deposit fresh r) c) := by
  obtain ⟨listed,rfl,rfl⟩ := guarded
  cases row : f.row with
  | none =>
    simp only [write,row,Option.isNone_none,ite_true] at result
    cases result
    simp [store,after,snapshot,row,market,listed,position,Frame.approved,changes,
      CodeMarginDecode.fresh,CodeMarginDecode.pair,key,value,set,health,evaluate,
      MarginExecution.Projection.empty,CodeMarginExecution.rated,CodeMarginExecution.rating,
      mode,CodeMarginSpec.rating]
  | some x =>
    simp [write,row] at result
    subst c
    simp [store,changes,CodeMarginDecode.pair,key,value,set,after,snapshot,row,market,
      listed,position,health,scoreRead,CodeMarginExecution.rated]

private theorem withdrawWrites (r : Recalc) (guarded : Fits f (.withdraw r))
    (result : write f (.withdraw r) = some c) :
    store f (changes (.withdraw r)) = some (after f (.withdraw r) c) := by
  cases row : f.row with
  | none => simp [write,row] at result
  | some x =>
    obtain ⟨bound,rfl⟩ := guarded.2 x row
    simp [write,row] at result
    subst c
    simp [store,changes,CodeMarginDecode.pair,key,value,set,after,snapshot,row,market,
      guarded.1,position,health,scoreRead,CodeMarginExecution.rated,guard,quantity,bound]

private theorem lockWrites (r : Recalc) (guarded : Fits f (.lock r))
    (result : write f (.lock r) = some c) :
    store f (changes (.lock r)) = some (after f (.lock r) c) := by
  cases row : f.row with
  | none => simp [write,row] at result
  | some x =>
    have eq := guarded.2 x row
    simp [write,row,eq] at result
    subst c
    simp [store,changes,CodeMarginDecode.pair,key,value,set,after,snapshot,row,market,
      guarded.1,position,health,scoreRead,CodeMarginExecution.rated,eq]

private theorem releaseWrites (r : Recalc) (guarded : Fits f (.release r))
    (result : write f (.release r) = some c) :
    store f (changes (.release r)) = some (after f (.release r) c) := by
  cases row : f.row with
  | none => simp [write,row] at result
  | some x =>
    obtain ⟨bound,rfl⟩ := guarded.2 x row
    simp [write,row] at result
    subst c
    simp [store,changes,CodeMarginDecode.pair,key,value,set,after,snapshot,row,market,
      guarded.1,position,health,scoreRead,CodeMarginExecution.rated,guard,bound]

private theorem calculatedCharge (x : Account n) (row : f.row = some x) (listed : f.listed = true)
    (rate : f.configured = false → f.rate = 500*S)
    (tick : f.explicit = false → f.market.tick = 1) :
    quantity f (snapshot f) (owed f.explicit f.configured) =
      some (charge x.exposure f.rate f.market.tick) := by
  have defaultRate : (if f.configured then some f.rate else none).getD (500*S) = f.rate := by
    split
    · rfl
    · rename_i noRate
      simp only [Bool.not_eq_true] at noRate
      simp [rate noRate]
  have scale : (if f.explicit then f.market.tick else 1) = f.market.tick := by
    cases h : f.explicit
    · exact (tick h).symm
    · rfl
  have notInput : owed f.explicit f.configured ≠ .qty := by intro h; cases h
  have notBalance : owed f.explicit f.configured ≠ value 3 := by intro h; cases h
  simp [quantity,notInput,notBalance,guard,snapshot,market,listed,row,position,defaultRate,scale]
  rfl

theorem deduction (v : Cell) (guarded : Fits f (.liquidate v)) (x : Account n)
    (row : f.row = some x) : ∃ q, actual f x v = some q ∧
      quantity f (snapshot f) v = some q ∧ q ≤ x.collateral := by
  obtain ⟨listed,rate,tick,amount⟩ := guarded
  simp only [amount x row,taken,decide_eq_true_eq]
  split
  · exact ⟨x.collateral,rfl,by simp [quantity,value,key,snapshot,row,position],Nat.le_refl _⟩
  · rename_i cap
    exact ⟨_,rfl,calculatedCharge x row listed rate tick,Nat.le_of_not_gt cap⟩

private theorem liquidateWrites (v : Cell) (guarded : Fits f (.liquidate v))
    (result : write f (.liquidate v) = some c) :
    store f (changes (.liquidate v)) = some (after f (.liquidate v) c) := by
  cases row : f.row with
  | none => simp [write,row] at result
  | some x =>
    obtain ⟨q,resolved,amount,bound⟩ := deduction v guarded x row
    simp [write,row,resolved] at result
    subst c
    have balance : (snapshot f).position.collateral = some x.collateral := by
      simp [snapshot,position,row]
    simp [store,changes,CodeMarginDecode.pair,key,value,set,amount,balance,guard,bound]
    simp [after,snapshot,row,market,guarded.1,position,health,evaluate]

theorem evaluated (guarded : Fits f e) (result : write f e = some c) :
    store f (changes e) = some (after f e c) := by
  cases e with
  | register => exact registerWrites guarded result
  | configure => exact configureWrites guarded result
  | approve => exact approveWrites guarded result
  | deposit fresh r => exact depositWrites fresh r guarded result
  | withdraw r => exact withdrawWrites r guarded result
  | lock r => exact lockWrites r guarded result
  | release r => exact releaseWrites r guarded result
  | liquidate v => exact liquidateWrites v guarded result

theorem staged (canonical : Canonical f) (parsed : parse (spec (select f)) = some raw)
    (resolved : resolve f raw = some p) :
    store f (writes (spec (select f)).log) = some (after f raw.edit p.change) := by
  rw [ordered parsed]
  rw [CodeMarginDecode.decoded] at parsed
  obtain ⟨change,wrote,rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨ops,_,last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨returned,_,eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  exact evaluated (selected canonical parsed) wrote

theorem prepared (canonical : Canonical f) (plan : CodeMarginExecution.dry f = some p) :
    ∃ raw, parse (spec (select f)) = some raw ∧ Fits f raw.edit ∧
      store f (writes (spec (select f)).log) = some (after f raw.edit p.change) := by
  obtain ⟨raw,hit,resolved⟩ := Option.bind_eq_some_iff.mp plan
  have parsed := (CodeMarginDecode.decoded (select f)).trans hit
  exact ⟨raw,parsed,selected canonical hit,staged canonical parsed resolved⟩

end SoraSwap.CodeMarginStorage

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginBook
import SoraSwap.CodeMarginPosting

/-! The account namespace is global. A deposit at a different market
must see the occupied row. Withdrawal and liquidation instead read their
market from storage. The caller cannot choose the result of a comparison. -/
namespace SoraSwap.CodeMarginRouting
open CodeMarginBook (Book)
open CodeMarginHistory (Attempt Method Role)
open CodeMarginSelect (Frame input tick)
open CodeMarginExecution (dry Proposal)
open CodeMarginPlan (install)
open MarginExecution (Config Account State)
open Markets.Margin (S)
variable {n m k : Nat}

structure Directory where
  digits : Ledger.Asset → Option Nat
  found : Ledger.Asset → Bool

structure Registration (n k : Nat) where
  market : Fin k
  actor : Fin n
  asset : Ledger.Asset
  vault : Fin n
  risk : Int
  threshold : Int
  admin : Bool

structure Request (n m k : Nat) where
  market : Fin k
  actor : Fin n
  id : Fin m
  method : Method
  granted : Role → Bool
  auth : Ledger.Admit n

def valid (r : Registration n k) : Prop :=
  0 < r.risk ∧ r.risk ≤ (10000*S : Nat) ∧ 0 < r.threshold ∧ r.threshold ≤ (10000*S : Nat)

def config (d : Directory) (r : Registration n k) : Config n :=
  ⟨r.actor,r.vault,r.asset,r.risk.toNat,r.threshold.toNat,tick (d.digits r.asset)⟩

def opening (d : Directory) (b : Book n m k) (r : Registration n k) : Frame n :=
  ⟨.register,r.actor,config d r,(b.markets r.market).isSome,none,false,0,r.risk,r.threshold,0,
    false,500*S,false,false,(d.digits r.asset).isSome⟩

def target (b : Book n m k) (r : Request n m k) :=
  match r.method with
  | .account (.withdraw _) | .account .liquidate => (b.linked r.id).getD r.market
  | _ => r.market

def state (b : Book n m k) (i : Fin k) : State n m := ⟨b.ledger,b.rate i,b.row⟩

def attempt (d : Directory) (b : Book n m k) (r : Request n m k) (c : Config n) : Attempt n m :=
  ⟨r.actor,r.id,r.method,r.granted,decide (b.linked r.id = some (target b r)),d.found c.asset,r.auth⟩

def frame (d : Directory) (b : Book n m k) (r : Request n m k) (c : Config n) :=
  input c (state b (target b r)) (attempt d b r c)
    (b.rates (target b r)).isSome (b.stored r.id) (d.digits c.asset).isSome

def Coherent (b : Book n m k) : Prop :=
  (∀ j, b.row j = none → b.linked j = none ∧ b.stored j = false) ∧
  (∀ j x, b.row j = some x → ∃ i c, b.linked j = some i ∧ b.markets i = some c) ∧
  (∀ i, b.markets i = none → b.rates i = none)

def Stable (d : Directory) (b : Book n m k) :=
  ∀ i c, b.markets i = some c → MarginExecution.Projection.valid c ∧ c.tick = tick (d.digits c.asset)

variable {d : Directory} {b : Book n m k} {r : Request n m k} {c : Config n}

theorem configured {o : Registration n k} (h : valid o) :
    MarginExecution.Projection.valid (config d o) := by
  unfold valid at h
  simp only [config,MarginExecution.Projection.valid,tick]
  exact ⟨by omega,by omega,by omega,by omega,Nat.pow_pos (by decide)⟩

theorem opened (d : Directory) (b : Book n m k) (r : Registration n k) :
    dry (opening d b r) = some ⟨.register (config d r),[],none⟩ ↔
      b.markets r.market = none ∧ valid r := by
  rw [CodeMarginPlan.registration _ rfl]
  simp [install,opening,valid,config]

theorem implicitMarket {x : Account n} (ok : Coherent b) (row : b.row r.id = some x)
    (implicitCall : (∃ q, r.method = .account (.withdraw q)) ∨ r.method = .account .liquidate) :
    b.linked r.id = some (target b r) ∧ ∃ c, b.markets (target b r) = some c := by
  obtain ⟨i,c,link,listed⟩ := ok.2.1 _ _ row
  rcases implicitCall with ⟨q,h⟩|h <;> simp [target,h,link] <;> exact ⟨c,listed⟩

theorem bound {t : State n m}
    (hit : CodeMarginHistory.execute c (state b (target b r)) (attempt d b r c) = some t)
    {call : MarginExecution.Call} (meth : r.method = .account call)
    (ok : Coherent b) : b.row r.id = none ∨ b.linked r.id = some (target b r) := by
  cases h : b.row r.id with
  | none => exact .inl rfl
  | some x =>
    right
    have allowed := (Bool.and_eq_true_iff.mp (CodeMarginHistory.authorized hit)).2
    cases call with
    | withdraw q => exact (implicitMarket ok h (.inl ⟨q,meth⟩)).1
    | liquidate => exact (implicitMarket ok h (.inr meth)).1
    | _ => simp [attempt,state,meth,h] at allowed; exact allowed

theorem absent (ok : Coherent b) (missing : b.markets (target b r) = none) :
    dry {frame d b r c with listed := false} = none := by
  have noLink : b.row r.id = none ∨ b.linked r.id ≠ some (target b r) := by
    cases h : b.row r.id with
    | none => exact .inl rfl
    | some x =>
      right
      intro eq
      obtain ⟨i,c,link,listed⟩ := ok.2.1 _ _ h
      rw [eq] at link
      rw [← Option.some.inj link,missing] at listed
      contradiction
  have auto : ((∃ q, r.method = .account (.withdraw q)) ∨ r.method = .account .liquidate) →
      b.row r.id = none := by
    intro meth
    cases h : b.row r.id with
    | none => rfl
    | some x =>
      obtain ⟨_,u,listed⟩ := implicitMarket ok h meth
      rw [missing] at listed
      contradiction
  cases meth : r.method with
  | penalty => rw [CodeMarginPlan.configure _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]; rfl
  | account call =>
    cases call
    case' deposit => rw [CodeMarginPlan.deposit _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]
    case' withdraw q =>
      rw [CodeMarginPlan.withdraw _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]
      have empty := auto (.inl ⟨q,meth⟩)
    case' approve => rw [CodeMarginPlan.approval _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]
    case' lock => rw [CodeMarginPlan.lock _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]
    case' release => rw [CodeMarginPlan.release _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]
    case' liquidate =>
      rw [CodeMarginPlan.liquidation _ (by simp [frame,input,attempt,meth,CodeMarginSelect.base])]
      have empty := auto (.inr meth)
    all_goals
      rcases noLink with h | h <;>
        simp [frame,input,attempt,state,CodeMarginSelect.base,CodeMarginPlan.plan,
          CodeMarginPlan.enabled,MarginExecution.Projection.prepare, *]

end SoraSwap.CodeMarginRouting

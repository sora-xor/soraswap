/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaSpec
import SoraSwap.Redemption

/-!
Host observations for an issued market with stable, consistent records.
Read NAV precision from the asset definition. A missing scale denotes
28 decimal places. A missing settlement window denotes 7200 blocks.
-/
namespace SoraSwap.CodeRwaSelect
open Redemption (Config State Action Ticket)
open CodeRwaMachine (Path)

variable {n m : Nat}

structure Encoding where
  scale : Option (Fin 29)
  window : Option Nat
  deriving DecidableEq

def unit (z : Encoding) := 10 ^ (28 - (z.scale.getD 28).val)

def Accurate (z : Encoding) (c : Config n) (s : State n m) : Prop :=
  unit z = c.tick ∧ z.window.getD 7200 = s.window

/-- This image predates the holder's minimum payout. It runs the current
operation exactly when that minimum is zero. -/
def Plain : Action m → Prop
  | .request _ _ low => low = 0
  | _ => True

def floorQuote (tick shares price : Nat) :=
  (shares * price / (10^28) / tick) * tick

theorem positive (z : Encoding) : 0 < unit z :=
  Nat.pow_pos (by decide)

theorem exact_quote {z : Encoding} {c : Config n} {s : State n m}
    (layout : Accurate z c s) (shares : Nat) :
    floorQuote (unit z) shares s.price = Redemption.Projection.quote c shares s.price := by
  rw [floorQuote,layout.1,Nat.div_div_eq_div_mul,Nat.mul_comm (10^28)]
  rfl

theorem floor (z : Encoding) (shares price : Nat) :
    let payout := floorQuote (unit z) shares price
    payout * 10^28 ≤ shares * price ∧ shares * price < (payout + unit z) * 10^28 ∧
    unit z ∣ payout := by
  simp only [floorQuote,Nat.div_div_eq_div_mul,Nat.mul_comm (10^28)]
  exact Pricing.floor_spec _ _ _ (by decide) (positive z)

theorem minimum (z : Encoding) (q price : Nat) :
    0 < floorQuote (unit z) q price ↔ unit z * 10^28 ≤ q * price := by
  have pos := positive z
  obtain ⟨lo,hi,aligned⟩ := floor z q price
  constructor
  · intro nonzero
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd nonzero aligned)) lo
  · intro enough
    by_cases zero : floorQuote (unit z) q price = 0
    · rw [zero,Nat.zero_add] at hi
      exact (Nat.not_lt_of_le enough hi).elim
    · omega

def issue (occupied : Bool) (price total : Nat) : Path :=
  if occupied then .issue .taken
  else if price = 0 then .issue .price
  else if total = 0 then .issue .supply
  else .issue .ok

def report (c : Config n) (s : State n m) (a : Fin n) (price total status : Nat) : Path :=
  if a ≠ c.controller then .report .controller
  else if price = 0 then .report .price
  else if status < 1 then .report .low
  else if 3 < status then .report .high
  else if total < s.reserved then .report .short
  else .report .ok

def window (c : Config n) (a : Fin n) (slots : Nat) : Path :=
  if a ≠ c.controller then .window .controller
  else if slots < 1 then .window .low
  else if 1000000 < slots then .window .high
  else .window .ok

def request (z : Encoding) (s : State n m) (id : Fin m) (q : Nat) : Path :=
  if s.status ≠ 1 then .request .inactive
  else if (s.ticket id).isSome then .request .duplicate
  else if q = 0 then .request .zero
  else if s.total < s.reserved then .request .depleted
  else if s.total - s.reserved < q then .request .short
  else if floorQuote (unit z) q s.price = 0 then .request (.dust z.scale.isSome)
  else .request (.ok z.scale.isSome z.window.isSome)

def settle (c : Config n) (s : State n m) (a : Fin n) (slot : Nat) (id : Fin m) : Path :=
  match s.ticket id with
  | none => .settle .missing
  | some r =>
    if a ≠ c.controller then .settle .controller
    else if r.status ≠ 1 then .settle .closed
    else if r.deadline < slot then .settle .expired
    else if s.total < s.reserved then .settle .depleted
    else if s.reserved < r.shares then .settle .short
    else .settle .ok

def cancel (s : State n m) (a : Fin n) (id : Fin m) : Path :=
  match s.ticket id with
  | none => .cancel .missing
  | some r =>
    if r.status ≠ 1 then .cancel .closed
    else if r.owner ≠ a then .cancel .owner
    else if s.reserved < r.shares then .cancel .short
    else .cancel .ok

def select (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat) :
    Action m → Path
  | .report p t h => report c s a p t h
  | .window k => window c a k
  | .request i q _ => request z s i q
  | .settle i => settle c s a slot i
  | .cancel i => cancel s a i

def method : Action m → CodeRwaBlocks.Action
  | .report .. => .report
  | .window _ => .window
  | .request .. => .request
  | .settle _ => .settle
  | .cancel _ => .cancel

theorem entrypoint (z : Encoding) (c : Config n) (s : State n m) (a : Fin n)
    (slot : Nat) (op : Action m) : (select z c s a slot op).action = method op := by
  cases op <;> simp only [select,report,window,request,settle,cancel] <;>
    repeat' first | rfl | split

end SoraSwap.CodeRwaSelect

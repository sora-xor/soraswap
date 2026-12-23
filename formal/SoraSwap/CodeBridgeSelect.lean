/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeSpec
import SoraSwap.BridgeCustody

/-! Choose the first failing guard from a complete registered route.
Optional maps may store their default explicitly or omit it. A nondefault
value necessarily has a stored row. Controls and route bindings are fixed
for one call. The caller of a receive is distinct from its recipient role. -/
namespace SoraSwap.CodeBridgeSelect
open Settlement (Registry Controls State Call)
open CodeBridgeMachine (Path Listing)
open BridgeCustody (Book)
open Ledger (Asset)

variable {n : Nat}

structure Registration (n : Nat) where
  enabled : Bool
  treasury : Fin n
  coin : Asset
  fee : Nat
  caller : Fin n
  key : Nat
  asset : Asset
  home : Int
  decimals : Int

def listing (s : Book n) (r : Registration n) : Listing :=
  if !r.enabled then .disabled
  else if (s.entries r.key).isSome then .duplicate
  else if r.home < 0 then .domain
  else if r.decimals < 0 then .low
  else if 28 < r.decimals then .high
  else if r.caller = r.treasury then .treasury
  else if r.fee = 0 then .free else .paid

structure Encoding where
  key : Bool := false
  enabled : Bool := false
  paused : Bool := false
  home : Bool := false
  held : Bool := false
  nonce : Bool := false
  seen : Bool := false
  deriving DecidableEq

def compact : Encoding := {}

def stored (z : Encoding) (c : Registry n) (p : Controls n) (s : State n) (e : Call n) :
    Encoding :=
  let k := c.key e.route
  ⟨z.key || p.registered e.route,z.enabled || p.enabled e.route,z.paused || p.paused (c.asset k),
   z.home || c.homeDomain k != 0,z.held || s.locked k != 0,
   z.nonce || s.nextNonce e.route != 1,z.seen || s.consumed e.id⟩

def opening (b : Encoding) (c : Registry n) (p : Controls n) (e : Call n) : Option Path :=
  let inbound := !e.outgoing
  if !p.registered e.route then some (.denied inbound (if b.key then .owner else .key))
  else if !p.enabled e.route then some (.denied inbound (.disabled b.enabled))
  else if p.paused (c.asset (c.key e.route)) then some (.denied inbound .paused)
  else none

def outbound (b : Encoding) (c : Registry n) (s : State n) (e : Call n) (a : Fin n) : Path :=
  let k := c.key e.route
  if (s.outbound e.id).isSome then .lock b.paused .duplicate
  else if e.amount = 0 then .lock b.paused .zero
  else if c.homeDomain k ≠ 0 then .lock b.paused (.burned b.nonce)
  else if a = c.vault k then .lock b.paused (.self b.nonce b.home)
  else .lock b.paused (.moved b.nonce b.home b.held)

def inbound (b : Encoding) (c : Registry n) (s : State n) (e : Call n) (a : Fin n) : Path :=
  let k := c.key e.route
  if e.amount = 0 then .finalize b.paused .zero
  else if s.consumed e.id then .finalize b.paused .used
  else if c.homeDomain k ≠ 0 then .finalize b.paused (.minted b.seen)
  else if s.locked k < e.amount then .finalize b.paused (.short b.seen b.home b.held)
  else if a = c.vault k then .finalize b.paused (.vault b.seen b.home)
  else .finalize b.paused (.released b.seen b.home)

def select (z : Encoding) (c : Registry n) (p : Controls n) (s : State n) (e : Call n) : Path :=
  let b := stored z c p s e
  match e.direction with
  | .send a _ => (opening b c p e).getD (outbound b c s e a)
  | .receive a r =>
    if a ≠ p.proofAuthority then .unauthorized
    else (opening b c p e).getD (inbound b c s e r)

theorem method (z : Encoding) (c : Registry n) (p : Controls n) (s : State n) (e : Call n) :
    (select z c p s e).action = if e.outgoing then .lock else .finalize := by
  cases e with
  | mk route id q dir =>
    cases dir <;> simp only [select,opening,Call.outgoing,outbound,inbound] <;>
      repeat' first | rfl | split

end SoraSwap.CodeBridgeSelect

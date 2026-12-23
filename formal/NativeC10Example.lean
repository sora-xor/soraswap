/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Handlers
import NativeProgramExample

/-!
A synthetic SALE batch retained behind an unrelated queue entry. The
issuer and holder use different active subjects. The identifiers for
runtime context and entrypoint grants are opaque here. The example checks
the native asset handlers, leaving validation of those identifiers external.
-/
namespace SoraSwap.NativeC10Example

open CodeC10HostQueue (Origin State Effect Pricing stamp change)
open CodeC10HostBatch (stage)
open CodeC10HostLimits (suffix)
open NativeC10Host (translate)
open NativeC10Host.Example (layout)
open NativeC10Routing (Domains actor dispatch rules)
open NativeC10Handlers (Handled ready)
open NativeProgramExample (opening created burned issue pay destroy rows once)
open NativeFunding (payer vault transfer)
open NativeHandlerIssuance (domain mintEvent burnEvent)
open SignedFunding (unit)

def domains : Domains := fun s => if s = "soraswap.universal" then some domain else none

def issuer : Origin := ⟨1,some ⟨0,40⟩,some 17⟩
def holder : Origin := ⟨0,some ⟨1,41⟩,some 18⟩
def create : Effect 2 := ⟨stamp issuer,.register 7 "soraswap.universal"⟩
def mint : Effect 2 := ⟨stamp issuer,.mint 7 0 unit⟩
def move : Effect 2 := ⟨stamp issuer,.move 7 0 1 unit .global⟩
def burn : Effect 2 := ⟨stamp holder,.burn 7 1 unit⟩
def sale := [create,mint,move,burn]

def prior : Effect 2 := ⟨stamp ⟨9,none,none⟩,.other 33⟩
def start : State 2 := ⟨⟨[prior],0⟩,⟨⟨1,69⟩,false⟩⟩
def fees : Pricing 2 := ⟨fun _ => some 3,fun _ => some 5,⟨6,414⟩⟩
def fresh : CodeC10Queue.Catalog := fun _ => none
def retained : State 2 := ⟨⟨prior :: sale,2⟩,⟨⟨5,345⟩,false⟩⟩
def batch := suffix start retained

theorem staged :
    stage (some fresh) fees start sale = some (retained,[3,3,3,3]) ∧
    CodeC10Queue.Valid change retained.queued ∧ batch = sale := by
  have ok : stage (some fresh) fees start sale = some (retained,[3,3,3,3]) := by rfl
  have valid : CodeC10Queue.Valid change start.queued := by
    exact CodeC10Queue.pushed (CodeC10Queue.initial change) prior
  exact ⟨ok,(CodeC10HostBatch.ordered ok valid).1,rfl⟩

theorem dispatched :
    dispatch layout domains create = some (NativeProgramExample.register 1) ∧
    dispatch layout domains mint = some issue ∧
    dispatch layout domains move = some pay ∧
    dispatch layout domains burn = some destroy ∧
    NativeC10Handlers.calls layout domains batch = some (NativeProgramExample.calls 1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The first effect installs global routing for every later row. -/
theorem routed (p : NativeC10Routing.Policy) : ready layout p batch := by
  exact ⟨trivial,rfl,rfl,rfl,trivial⟩

theorem handled :
    Handled layout domains opening batch (NativeProgramExample.calls 1) rows (burned 1) := by
  exact NativeC10Handlers.produce once.execution dispatched.2.2.2.2 (routed _)

theorem applied :
    NativeC10Handlers.apply layout domains opening batch = some (burned 1) ∧
    rows.map NativeDirect.Row.actor = batch.map actor ∧
    batch.map actor = [payer.account,payer.account,payer.account,vault.account] ∧
    translate layout batch = some [NativeProgramExample.creation,mintEvent,transfer,burnEvent] ∧
    (burned 1).numeric.ledger.supply payer.definition = 0 ∧
    (burned 1).numeric.fam.mintability payer.definition = .never := by
  refine ⟨?_,handled.exact.2.2.1,rfl,handled.exact.2.2.2,?_,NativeProgramExample.one_use.2⟩
  · rw [NativeC10Handlers.apply,handled.exact.1]
    exact congrArg Except.toOption (NativeProgramExample.runs once)
  · exact congrArg Prod.fst once.burn

/-- The sender is the other account. Without an active issuer the amount
and destination stay fixed, but this sender cannot mint or spend for it. -/
def sender : Origin := ⟨issuer.sender,none,none⟩
def otherMint := {mint with origin := stamp sender}
def otherMove := {move with origin := stamp sender}

private def rejected (x : Except Iroha.Err NativeProgram.Store) :=
  match x with
  | .error e => some e
  | .ok _ => none

private theorem denied {cs : List NativeProgram.Call}
    (h : rejected (NativeProgram.run (created 1) cs) = some .unauthorized) :
    NativeProgram.run opening (NativeProgramExample.register 1 :: cs) = .error .unauthorized := by
  have first := (NativeProgramExample.registered (word := 1) (p := .once) rfl).ok
  rw [NativeProgram.run,first]
  change NativeProgram.run (created 1) cs = .error .unauthorized
  cases result : NativeProgram.run (created 1) cs <;> simp [result,rejected] at h ⊢
  exact h

set_option maxRecDepth 8192 in
theorem unauthorized :
    dispatch layout domains otherMint = some (.mint vault.account payer unit) ∧
    dispatch layout domains otherMove = some (.transfer vault.account payer vault.account unit) ∧
    NativeC10Handlers.apply layout domains opening [create,otherMint] = none ∧
    NativeC10Handlers.apply layout domains opening [create,mint,otherMove,burn] = none := by
  refine ⟨rfl,rfl,?_,?_⟩
  · have bad := denied (cs := [.mint vault.account payer unit]) (by decide +kernel)
    exact congrArg Except.toOption bad
  · have bad := denied (cs := [issue,.transfer vault.account payer vault.account unit,destroy])
      (by decide +kernel)
    exact congrArg Except.toOption bad

theorem unsupported :
    dispatch layout domains {create with instruction := .register 7 "unknown"} = none ∧
    dispatch layout domains {move with instruction := .move 7 0 1 unit (.dataspace 0)} = none ∧
    NativeC10Handlers.apply layout domains opening retained.queued.items = none := by
  exact ⟨rfl,rfl,rfl⟩

/-- A fifth effect fits the host's meter. The handler's Once budget is
already consumed, so committing the extended batch restores the opening store. -/
theorem exhausted :
    stage (some fresh) fees start (sale ++ [mint]) =
      some (⟨⟨prior :: (sale ++ [mint]),2⟩,⟨⟨6,414⟩,false⟩⟩,[3,3,3,3,3]) ∧
    NativeC10Handlers.apply layout domains opening (batch ++ [mint]) = none ∧
    (NativeC10Handlers.calls layout domains (batch ++ [mint])).map (NativeProgram.commit opening) =
      some (⟨some .policy,[]⟩,opening) := by
  have extended : NativeC10Handlers.calls layout domains (batch ++ [mint]) =
      some (NativeProgramExample.calls 1 ++ [issue]) := by rfl
  refine ⟨rfl,?_,?_⟩
  · rw [NativeC10Handlers.apply,extended]
    exact congrArg Except.toOption NativeProgramExample.exhausted.1
  · rw [extended,Option.map_some,NativeProgramExample.rollback.1]

end SoraSwap.NativeC10Example

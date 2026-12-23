/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalExamples
import C10ReturnExamples
import SoraSwap.CodeC10PriceReceipt

/-! Replay the compiled cover transfer and the router's account query.
Host replies, gas readings, balances and retained byte counts are synthetic. -/
namespace GuestPrices
open SoraSwap
open GuestPrincipal (guest event visit payment single position atTransfer actual mask
  identifier paid quantity protectedAmount privateQuantity)
open GuestChildren (env)
open CodeC10PrincipalChecks (ctx stop)
open CodeC10PriceReceipt (verify)
open CodeC10PriceReplay (run)
open CodeC10PricePlan (make walk)
open CodeC10PriceDebit (Reading evaluate)
open CodeC10PriceSchedule (check schedule production)
open CodeC10PrincipalFrame (decoder)
open CodeC10DeliveryPacket (state)

private theorem plan : make env 1 guest [] [] [] [] = some (.write event .done) := by
  simp only [make,single,Option.bind_some,walk,position.2.2,show (0x2c : Nat) ≠ 0xa9 by decide,↓reduceIte]
  rfl

private theorem cut : state event.guest event.event.cut = some atTransfer := by
  change state guest visit.cut = _
  rw [position.1]
  exact (Option.some_get _).symm

private theorem price : check ctx actual event.window = some ⟨180,180⟩ := by
  simp only [check,paid,bind,pure,Option.bind_some,schedule,identifier]
  rfl

private theorem factor (a : CodeC10PrincipalTree.Visit) (s : CodeC10Guest.State)
    (m : Reading) (got : state a.guest a.event.cut = some s) :
    evaluate ctx a m = (check ctx (CodeC10PrincipalBatch.frame a m.policy s) a.window).map
      (CodeC10PriceDebit.Payment.mk m.before) := by
  simp only [evaluate,got,bind,pure,Option.bind_some]
  cases check ctx (CodeC10PrincipalBatch.frame a m.policy s) a.window <;> rfl

private theorem reading (before : Nat) :
    evaluate ctx event ⟨mask,before⟩ = some ⟨before,⟨180,180⟩⟩ := by
  exact (factor event atTransfer ⟨mask,before⟩ cut).trans
    (congrArg (Option.map (CodeC10PriceDebit.Payment.mk before)) price)

def transfer (ms : List Reading) := verify ctx env 1 guest [] [] [] [] ms

private theorem direct (ms : List Reading) :
    transfer ms = (do
      let (payments,[]) ← run ctx (.write event .done) 100000 0 ms | none
      return payments) := by
  rw [transfer,verify,plan]
  rfl

theorem funded : transfer [⟨mask,185⟩] = some [⟨185,⟨180,180⟩⟩] := by
  simp only [direct,run,reading,show event.guest.ctx.gas = 100000 by rfl]
  rfl

theorem rejected :
    transfer [⟨mask,184⟩] = none ∧ transfer [] = none ∧
    transfer [⟨mask,185⟩,⟨mask,185⟩] = none := by
  simp only [direct,run,reading,show event.guest.ctx.gas = 100000 by rfl]
  exact ⟨rfl,rfl,rfl⟩

def hidden := {mask with labels := [⟨stop-1,stop⟩]}

private theorem relabel (a : CodeC10PrincipalTree.Visit) (s : CodeC10Guest.State) :
    CodeC10PrincipalBatch.frame a hidden s =
    let f := CodeC10PrincipalBatch.frame a mask s
    {f with target := {f.target with labels := [⟨stop-1,stop⟩]}} := by rfl

theorem protectedByte : transfer [⟨hidden,185⟩] = none := by
  have denied : evaluate ctx event ⟨hidden,185⟩ = none := by
    have frame : CodeC10PrincipalBatch.frame event hidden atTransfer = protectedAmount :=
      relabel event atTransfer
    have noPrice : check ctx (CodeC10PrincipalBatch.frame event hidden atTransfer) event.window = none := by
      simp only [frame,check,privateQuantity,bind,Option.bind_none]
    exact (factor event atTransfer ⟨hidden,185⟩ cut).trans
      (congrArg (Option.map (CodeC10PriceDebit.Payment.mk 185)) noPrice)
  simp only [direct,run,denied]
  rfl

open CodeC10HostFrame (Decoder decode)
open CodeC10GuestQueue (Window reads send replay)

def fees : CodeC10HostQueue.Pricing 2 := ⟨fun _ => none,fun _ => some 8,⟨1,72⟩⟩
def queue : CodeC10HostQueue.State 2 := ⟨CodeC10Queue.empty,⟨⟨0,0⟩,false⟩⟩

def settle (w : Window) (d : Decoder 2) (balance : Nat) :=
  let opening : Ledger.State 2 := ⟨fun _ => .closed,fun _ => balance,
    fun _ i => if i.val = 0 then balance else 0⟩
  CodeC10GuestLedger.settle (some fun _ => some .global) (production fees) (fun _ _ => true)
    queue opening [w] [⟨d,⟨0,some ⟨1,1⟩,some 7⟩⟩]

def balances (w : Window) (d : Decoder 2) (balance : Nat) := do
  let out ← settle w d balance
  return (out.ledger.balance 7 0,out.ledger.balance 7 1,out.ledger.supply 7,out.charges)

private theorem funding (w : Window) (d : Decoder 2) (ok : decode d w.id w.regs = some payment) :
    balances w d quantity = some (0,quantity,quantity,[180]) ∧ balances w d (quantity-1) = none := by
  simp only [balances,settle,CodeC10GuestLedger.settle,reads,replay,send,ok]
  decide +kernel

def reader := decoder ctx actual event.window.regs

theorem settlement :
    balances event.window reader quantity = some (0,quantity,quantity,[180]) ∧
    balances event.window reader (quantity-1) = none :=
  funding event.window reader paid

private theorem recorded (j : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence)
    (closed : CodeC10GuestTree.Closed compiled bundle targetCalls j [] [⟨[],CodeC10GuestCalls.place j v⟩])
    (ok : verify ctx env 1 j [] [] [] [] [⟨mask,185⟩] = some [⟨185,⟨180,180⟩⟩]) :
    CodeC10PriceReceipt.Certified ctx 1 j [] [] [] [⟨mask,185⟩] [⟨185,⟨180,180⟩⟩]
      [CodeC10PrincipalTree.Visit.window ⟨j,v⟩] :=
  CodeC10PriceReceipt.certified (env := env) closed ok

theorem certificate :
    CodeC10PriceReceipt.Certified ctx 1 guest [] [] [] [⟨mask,185⟩] [⟨185,⟨180,180⟩⟩] [event.window] :=
  recorded guest visit GuestPrincipal.journal.1 funded

theorem charges (out : CodeC10GuestLedger.Receipt 2)
    (ok : settle event.window reader quantity = some out) :
    [180] = out.charges ∧ CodeC10PriceReceipt.cost out.charges [] [] ≤ guest.ctx.gas := by
  unfold settle at ok
  have valid : CodeC10Queue.Valid CodeC10HostQueue.change queue.queued := CodeC10Queue.initial _
  exact CodeC10PriceReceipt.joined certificate (CodeC10GuestLedger.sound valid ok)

open GuestDelivery (child cursor)
open GuestReturns (router snapshot)

-- This router call has a return bill and no direct asset windows.
private theorem query (j k : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence)
    (limit : j.ctx.gas = 100000000) (only : j.calls = some [v]) (id : v.id = 0xa9)
    (ok : CodeC10ReturnDispatch.check env j v k cursor (snapshot 501) = some 99960)
    (done : k.calls = some []) :
    verify ctx env 1 j [.node k []] [.call cursor []] [.call (snapshot 501) []]
      [.call 3912506 ⟨300,201⟩ []] [] = some [] := by
  obtain ⟨_,_,_,_,_,_,_,_,fit,_⟩ := CodeC10ReturnDispatch.funded ok (by decide)
  have cap : k.ctx.gas = 100000 := fit.2.2.2.1
  simp only [verify,make,only,Option.bind_some,walk,id,↓reduceIte,ok,done,cap,bind,pure,limit]
  rfl

theorem accountQuery :
    verify ctx env 1 router [.node child []] [.call cursor []] [.call (snapshot 501) []]
      [.call 3912506 ⟨300,201⟩ []] [] = some [] :=
  query router child GuestReturns.visit rfl GuestReturns.called GuestReturns.id
    GuestReturns.funded GuestReturns.halt

end GuestPrices

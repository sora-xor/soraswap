/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalContext

/-! Check each wire record independently, then settle a synthetic global
transfer from the compiled guest. -/
namespace GuestPrincipal
open SoraSwap
open CodeC10PrincipalChecks (ctx fixture move stop)
open CodeC10PrincipalFrame (Frame decoder issue)
open CodeC10HostFrame (Word Decoder visible decode)
open CodeC10GuestQueue (Window)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem sender : wire actual 0x200100 = wire fixture 0x200100 := by decide +kernel
theorem receiver : wire actual 0x200200 = wire fixture 0x200200 := by decide +kernel
theorem asset : wire actual 0x200000 = wire fixture 0x200000 := by decide +kernel
theorem amount : wire actual 0x110000 = wire fixture 0x110000 := by decide +kernel

private theorem sameTransfer (a : Frame) (w : Window)
    (id : w.id = 0x2c) (args : CodePublish.frame 0x2c w.regs = CodePublish.frame 0x2c (move 0).regs)
    (see : visible (decoder ctx a w.regs) 0x2c)
    (src : wire a 0x200100 = wire fixture 0x200100)
    (dst : wire a 0x200200 = wire fixture 0x200200)
    (coin : wire a 0x200000 = wire fixture 0x200000)
    (qty : wire a 0x110000 = wire fixture 0x110000) :
    issue ctx a w = issue ctx fixture (move 0) := by
  have eq : decode (decoder ctx a w.regs) 0x2c w.regs =
      decode (decoder ctx a w.regs) 0x2c (move 0).regs :=
    CodeC10GuestAssets.window (op := .transfer) args
  have cap : visible (decoder ctx fixture (move 0).regs) 0x2c := by decide +kernel
  have svc : (move 0).id = 0x2c := rfl
  have ten : (move 0).regs 10 = 0x200100 := rfl
  have eleven : (move 0).regs 11 = 0x200200 := rfl
  have twelve : (move 0).regs 12 = 0x200000 := rfl
  have thirteen : (move 0).regs 13 = 0x110000 := rfl
  have fourteen : (move 0).regs 14 = 0 := rfl
  simp only [issue,id,svc,eq]
  simp only [decode,see,cap,Decoder.account,Decoder.asset,Decoder.amount,Decoder.space,
    ten,eleven,twelve,thirteen,fourteen,↓reduceIte,meaning,src,dst,coin,qty]

theorem identifier : event.window.id = 0x2c := by decide +kernel

set_option maxRecDepth 500 in
set_option maxHeartbeats 150000 in
theorem paid : issue ctx actual event.window = some payment :=
  (sameTransfer actual event.window identifier registers publicSlots sender receiver asset amount).trans
    CodeC10PrincipalChecks.transferred

open CodeC10GuestQueue (reads send replay)
open CodeC10GuestCalls (place)

def quantity := 25*10^26

def settle (w : Window) (d : Decoder 2) (balance : Nat) := do
  let opening : Ledger.State 2 := ⟨fun _ => .closed,fun _ => balance,
    fun _ i => if i.val = 0 then balance else 0⟩
  let fees : CodeC10HostQueue.Pricing 2 :=
    ⟨fun _ => some 3,fun _ => some 8,⟨1,72⟩⟩
  let queue : CodeC10HostQueue.State 2 := ⟨CodeC10Queue.empty,⟨⟨0,0⟩,false⟩⟩
  let out ← CodeC10GuestLedger.settle (some fun _ => some .global) fees (fun _ _ => true)
    queue opening [w] [⟨d,⟨0,some ⟨1,1⟩,some 7⟩⟩]
  return (out.ledger.balance 7 0,out.ledger.balance 7 1,out.ledger.supply 7,out.charges)

theorem funding (w : Window) (d : Decoder 2) (ok : decode d w.id w.regs = some payment) :
    settle w d quantity = some (0,quantity,quantity,[3]) ∧ settle w d (quantity-1) = none := by
  simp only [settle,CodeC10GuestLedger.settle,reads,replay,send,ok]
  decide +kernel

theorem balances :
    let d := decoder ctx actual event.window.regs
    settle event.window d quantity = some (0,quantity,quantity,[3]) ∧
      settle event.window d (quantity-1) = none :=
  funding event.window (decoder ctx actual event.window.regs) paid

theorem journal :
    CodeC10GuestTree.Closed compiled bundle targetCalls guest [] [⟨[],place guest visit⟩] ∧
    CodeC10PrincipalTree.collect 1 guest [] = some [event] := by
  refine ⟨⟨⟨List.mem_of_getElem? (i := 62) rfl,
      List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 10) rfl,rfl⟩,
      _,single,.write .transfer position.2.2 .nil⟩,?_⟩
  simp only [CodeC10PrincipalTree.collect,single,Option.bind_some,CodeC10PrincipalTree.walk,
    position.2.2,show (0x2c : Nat) ≠ 0xa9 by decide,↓reduceIte]
  rfl

def protectedAmount := {actual with target :=
  {actual.target with labels := [⟨stop-1,stop⟩]}}

theorem lastByte :
    visible (decoder ctx protectedAmount event.window.regs) 0x2c = false := by decide +kernel

private theorem refused (a : Frame) (w : Window) (id : w.id = 0x2c)
    (hidden : visible (decoder ctx a w.regs) 0x2c = false) : issue ctx a w = none := by
  simp [issue,decode,id,hidden,guard]

theorem privateQuantity : issue ctx protectedAmount event.window = none :=
  refused protectedAmount event.window identifier lastByte

end GuestPrincipal

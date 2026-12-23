/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverContext

/-! Prove the cover writer issues one global transfer. The amount
envelope at dispatch is exactly the one installed at entry. -/
namespace GuestCover
open SoraSwap
open GuestPrincipal (wire)
open CodeC10PrincipalChecks (amount user coin move)
open CodeC10PrincipalValue (interpret)
open CodeC10PrincipalFrame (Frame decoder issue)
open CodeC10HostFrame (Bank Word Decoder visible decode)
open CodeC10GuestQueue (Window)
open CodeC10GuestCalls (Invocation Origin place)
open IdentifierFrame (envelope)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem sender : wire actual 0x200100 = some (envelope senderId) := by decide +kernel
theorem receiver : wire actual 0x200200 = some (envelope (user 18)) := by decide +kernel
theorem asset : wire actual 0x200000 = some (envelope coin) := by decide +kernel
theorem quantity : wire actual 0x110000 = some amount := by decide +kernel

set_option maxRecDepth 500 in
theorem identifier : event.window.id = 0x2c := by
  have same (v : CodeC10GuestHistory.Occurrence) (id : v.id = 0x2c) :
      (CodeC10PrincipalTree.Visit.mk guest v).window.id = 0x2c := id
  exact same visit position.2.2

private theorem senderValue : interpret ctx (envelope senderId) = some (.account 0) := by
  have read (f : String → Option (Fin 2)) :
      interpret {ctx with account := f} (envelope senderId) =
      (do return .account (← f (Identifier.text 369 senderId))) := by rfl
  have found : ctx.account (Identifier.text 369 senderId) = some 0 := by
    simp only [ctx,↓reduceIte]
  have ok := read ctx.account
  rw [found] at ok
  exact ok

private theorem receiverValue : interpret ctx (envelope (user 18)) = some (.account 1) := by
  have read (f : String → Option (Fin 2)) :
      interpret {ctx with account := f} (envelope (user 18)) =
      (do return .account (← f (Identifier.text 369 (user 18)))) := by rfl
  have distinct : Identifier.text 369 (user 18) ≠ Identifier.text 369 senderId := by
    intro h
    have bad := I105.unique (a := [4,1] ++ List.replicate 48 18)
      (b := AccountHeader.identifier SignedExample.pk.val) (d := 369) (e := 369)
      (by decide) (by decide +kernel) h
    exact (by decide +kernel : _ ≠ _) bad.2
  have found : ctx.account (Identifier.text 369 (user 18)) = some 1 := by
    simp only [ctx,distinct,↓reduceIte]
  have ok := read ctx.account
  rw [found] at ok
  exact ok

private theorem assetValue : interpret ctx (envelope coin) = some (.asset 7) := by rfl
private theorem quantityValue : interpret ctx amount = some (.amount (25*10^26)) := by rfl

private theorem meaning (a : Frame) (b : Bank) (w : Word) :
    (decoder ctx a b).read w = (wire a w).bind (interpret ctx) := by
  simp only [decoder,CodeC10PrincipalValue.read,wire,bind,pure,Option.bind_assoc,Option.bind_some]

private theorem hit {a : Frame} {b : Bank} {w : Word} {raw : NoritoChecksum.Bytes}
    {v : CodeC10HostFrame.Value 2} (atPtr : wire a w = some raw) (ok : interpret ctx raw = some v) :
    (decoder ctx a b).read w = some v := by
  rw [meaning,atPtr]
  exact ok

private theorem resolved (d : Decoder 2) (w : Window)
    (id : w.id = 0x2c) (args : CodePublish.frame 0x2c w.regs = CodePublish.frame 0x2c (move 0).regs)
    (see : visible d 0x2c)
    (src : d.read 0x200100 = some (.account 0)) (dst : d.read 0x200200 = some (.account 1))
    (asset : d.read 0x200000 = some (.asset 7)) (qty : d.read 0x110000 = some (.amount (25*10^26))) :
    decode d w.id w.regs = some payment := by
  have eq : decode d 0x2c w.regs = decode d 0x2c (move 0).regs :=
    CodeC10GuestAssets.window (op := .transfer) args
  have ten : (move 0).regs 10 = 0x200100 := rfl
  have eleven : (move 0).regs 11 = 0x200200 := rfl
  have twelve : (move 0).regs 12 = 0x200000 := rfl
  have thirteen : (move 0).regs 13 = 0x110000 := rfl
  have fourteen : (move 0).regs 14 = 0 := rfl
  rw [id,eq]
  simp only [decode,see,Decoder.account,Decoder.asset,Decoder.amount,Decoder.space,
    ten,eleven,twelve,thirteen,fourteen,↓reduceIte,src,dst,asset,qty]
  rfl

set_option maxRecDepth 500
theorem paid : issue ctx actual event.window = some payment :=
  resolved (decoder ctx actual event.window.regs) event.window identifier registers publicSlots
    (hit sender senderValue) (hit receiver receiverValue) (hit asset assetValue) (hit quantity quantityValue)

private theorem launchedFacts (j : Invocation)
    (ok : CodeC10ArgumentBrowser.launch seed (some record) = some j) :
    Origin compiled bundle j ∧ j.ctx.gas = 1875000 := by
  obtain ⟨_,_,_,_,rfl,_⟩ := (CodeC10ArgumentBrowser.started ok).frame
  exact ⟨⟨List.mem_of_getElem? (i := 62) rfl,
    List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 10) rfl,rfl⟩,rfl⟩

theorem gas : guest.ctx.gas = 1875000 := (launchedFacts guest launched).2

theorem journal :
    CodeC10GuestTree.Closed compiled bundle targetCalls guest [] [⟨[],place guest visit⟩] ∧
    CodeC10PrincipalTree.collect 1 guest [] = some [event] := by
  refine ⟨⟨(launchedFacts guest launched).1,_,single,.write .transfer position.2.2 .nil⟩,?_⟩
  simp only [CodeC10PrincipalTree.collect,single,Option.bind_some,CodeC10PrincipalTree.walk,
    position.2.2,show (0x2c : Nat) ≠ 0xa9 by decide,↓reduceIte]
  rfl

end GuestCover

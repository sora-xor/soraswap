/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalExamples
import C10ArgumentExamples
import SoraSwap.SignedExample

/-! Install a canonical 0.25 quantity into an initially zero heap and
execute the compiled cover writer with synthetic service replies.
Both the comparison and the publication inspect the argument bytes. -/
namespace GuestCover
open SoraSwap
open CodeC10ArgumentBrowser (Seed launch)
open CodeC10ArgumentHeap (copy)
open CodeC10GuestISA (Host set)
open CodeC10GuestCalls (Invocation)
open CodeC10PrincipalChecks (amount user coin move)
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalBatch (Policy frame)
open CodeC10DeliveryPacket (state)
open IdentifierFrame (envelope)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def senderId := Identifier.Id.account (AccountHeader.identifier SignedExample.pk.val)
def ctx : CodeC10PrincipalValue.Context 2 :=
  ⟨IdentifierSamples.profile,369,
   fun s => if s = Identifier.text 369 senderId then some 0 else
            if s = Identifier.text 369 (user 18) then some 1 else none,
   CodeC10PrincipalChecks.ctx.asset⟩

def record := EntryRecord.record (EntrySchema.hash GuestArguments.params) [amount]

def answers : Host := fun n id b port => do
  if n = 0 ∨ n = 12 then
    guard (b 10 = 0x110000 ∧
      GuestArguments.readAmount port (b 10).toNat = some (.quantity (25*10^26)))
  match n,id with
  | 0,0x1014e => guard (b 11 = 22636); return set 10 1
  | 12,0xe0 => return set 10 0x110000
  | 17,0x10143 => guard (b 10 = 0x130050 ∧ b 11 = 0x110000); return set 10 0x130060
  | _,_ => GuestPrincipal.answers n id b port

-- Preload only the three identity envelopes. A full INPUT cursor
-- places the amount at 0x110000 and both tables immediately after it.
def seed : Seed :=
  let m := copy (copy (fun _ => 0) 0x200000 (envelope coin)) 0x200100 (envelope senderId)
  ⟨(GuestWrite.funding true).source,{GuestWrite.context true with gas := 1875000,host := answers},
   GuestWrite.root,127,⟨0x110000,0x210000⟩,fun _ => 0,copy m 0x200200 (envelope (user 18))⟩

def guest : Invocation := (launch seed (some record)).get (by decide +kernel)
theorem launched : launch seed (some record) = some guest := (Option.some_get _).symm

theorem restored :
    CodeC10ArgumentRecord.restore IdentifierSamples.profile 369 GuestArguments.params guest.regs guest.mem =
      some [("amount",.quantity (25*10^26))] := by decide +kernel

theorem tables :
    guest.regs 10 = 0x110058 ∧ guest.regs 11 = 1 ∧ guest.regs 12 = 0x110060 ∧ guest.regs 13 = 1 ∧
    CodeC10ArgumentStart.arguments guest.regs guest.mem = some [amount] := by decide +kernel

def first := guest.calls.bind List.head?
theorem hasTransfer : first.isSome := by decide +kernel
def visit := first.get hasTransfer

theorem single : guest.calls = some [visit] := by
  have one {α : Type} (l : Option (List α)) (v : α)
      (len : l.map List.length = some 1) (head : l.bind List.head? = some v) :
      l = some [v] := by
    match l with
    | some [x] => cases Option.some.inj head; rfl
    | none | some [] | some (_::_::_) => simp at len
  exact one _ _ (by decide +kernel) (Option.some_get _).symm

theorem position : visit.cut = 82 ∧ visit.ordinal = 14 ∧ visit.id = 0x2c := by decide +kernel

def event : Visit := ⟨guest,visit⟩
def mask : Policy := GuestPrincipal.mask
def payment := GuestPrincipal.payment

theorem running : (state guest 82).isSome := by decide +kernel
def atTransfer := (state guest 82).get running
def actual := frame event mask atTransfer

theorem registers : CodePublish.frame 0x2c event.window.regs =
    CodePublish.frame 0x2c (move 0).regs := by decide +kernel

theorem publicSlots : CodeC10HostFrame.visible
    (CodeC10PrincipalFrame.decoder ctx actual event.window.regs) 0x2c := by decide +kernel

end GuestCover

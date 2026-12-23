/- SPDX-License-Identifier: Apache-2.0 -/
import C10ScrubReceipts
import C10OwnerCover

/-! Reuse a VM holding two private ranges and a tagged register for
the signed reserve writer. Vary the private byte and retain an external
three-row diagnostic recorder. Execute the reloaded image. -/
namespace ScrubCover
open SoraSwap
open CoverPayment
open GuestCover (seed payment ctx mask)
open OwnerCover (policy cfg)
open CodeC10ScrubState (Image)
open CodeC10ScrubTree (Plan)
open CodeC10Bitmap (Byte)
open CodeC10ArgumentBrowser (launch)
open CodeC10GuestCalls (Invocation)
open CodeC10PrincipalBatch (frame)
open CodeC10PrincipalFrame (Frame issue decoder)
open CodeC10HostFrame (Word Bank visible decode Decoder)
open CodeC10PrincipalChecks (move)
open CodeC10DeliveryPacket (state)
open IdentifierSamples (profile)
open GuestPrincipal (wire)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 512

def old (b : Byte) (capacity : Nat) : Image :=
  ⟨⟨0x100000,0x50000,0x700000⟩,0x700000,
    fun i => if i = 0x110000 ∨ i = 0x110001 ∨ i = 0x300000 then b else seed.mem i,
    [⟨0x110000,0x110002⟩,⟨0x300000,0x300001⟩],
    ⟨fun i => if i = 30 then b.zeroExtend 64 else 0,fun i => i == 30,false⟩,
    true,⟨[b],[b],[b]⟩,some ⟨true,capacity,1,3,[]⟩⟩

def plan (b : Byte) (capacity : Nat) : Plan := ⟨⟨old b capacity,seed,true⟩,[]⟩

theorem equivalent (a b : Byte) (capacity : Nat) :
    CodeC10ScrubTree.Equivalent (plan a capacity) (plan b capacity) := by
  refine ⟨⟨?_,rfl,rfl⟩,.nil⟩
  change CodeC10ScrubIsolation.Same (old a capacity) (old b capacity)
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · intro i miss
    have stack : i ≠ 0x300000 := by
      rintro rfl
      exact miss ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by decide⟩
    have heap : ¬(i = 0x110000 ∨ i = 0x110001) := by
      intro bad
      apply miss
      refine ⟨_,List.mem_cons_self,?_⟩
      dsimp [old]
      omega
    simp [old,stack,heap]
  · intro i miss
    have other : i ≠ 30 := by rintro rfl; exact miss ⟨by decide,by decide,rfl⟩
    simp [old,other]

theorem enough : (CodeC10ScrubTree.start policy (plan 0 3).root).isSome := by
  decide +kernel

def loaded := (CodeC10ScrubTree.start policy (plan 0 3).root).get enough

theorem prepared (b : Byte) : CodeC10ScrubTree.prepare policy (plan b 3) = some (loaded,[]) := by
  rw [CodeC10ScrubTree.isolated (equivalent b 0 3)]
  have ready : CodeC10ScrubTree.start policy (plan 0 3).root = some loaded := (Option.some_get _).symm
  rw [CodeC10ScrubTree.prepare,ready]
  simp [plan,CodeC10ScrubTree.build]

theorem denied (b : Byte) : CodeC10ScrubTree.prepare policy (plan b 2) = none := by
  rw [CodeC10ScrubTree.isolated (equivalent b 0 2)]
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

def hostSeed := CodeC10OwnerTree.seed policy loaded

theorem active : (launch hostSeed (some GuestCover.record)).isSome := by decide +kernel

def guest : Invocation := (launch hostSeed (some GuestCover.record)).get active

theorem launched : launch hostSeed (some GuestCover.record) = some guest :=
  (Option.some_get _).symm

theorem charged : (CodeC10OwnerJournal.done cfg guest).isSome := by decide +kernel

def first := guest.calls.bind List.head?
theorem found : first.isSome := by decide +kernel
def visit := first.get found

theorem position : visit.cut = 82 ∧ visit.ordinal = 14 ∧ visit.id = 0x2c := by decide +kernel

theorem running : (state guest 82).isSome := by decide +kernel
def event : CodeC10PrincipalTree.Visit := ⟨guest,visit⟩
def actual := frame event mask ((state guest 82).get running)

theorem single : guest.calls = some [visit] := by
  have one {α : Type} (l : Option (List α)) (v : α)
      (len : l.map List.length = some 1) (head : l.bind List.head? = some v) :
      l = some [v] := by
    match l with
    | some [x] => cases Option.some.inj head; rfl
    | none | some [] | some (_::_::_) => simp at len
  exact one _ _ (by decide +kernel) (Option.some_get _).symm

theorem installed (b : Byte) : CodeC10ScrubInstall.Installed (old b 3) seed loaded :=
  (CodeC10ScrubTree.prepared.mp (prepared b)).1.2.2

theorem registers : CodePublish.frame 0x2c event.window.regs =
    CodePublish.frame 0x2c (move 0).regs := by decide +kernel

theorem permitted : visible (decoder ctx actual event.window.regs) 0x2c := by
  decide +kernel

theorem values : wire actual 0x200100 = wire GuestCover.actual 0x200100 ∧
    wire actual 0x200200 = wire GuestCover.actual 0x200200 ∧
    wire actual 0x200000 = wire GuestCover.actual 0x200000 ∧
    wire actual 0x110000 = wire GuestCover.actual 0x110000 := by
  rw [GuestCover.sender,GuestCover.receiver,GuestCover.asset,GuestCover.quantity]
  decide +kernel

open Lean in
run_elab do
  for name in #[`ScrubCover.equivalent,
      `ScrubCover.enough,
      `ScrubCover.prepared,
      `ScrubCover.denied,
      `ScrubCover.active,
      `ScrubCover.launched,
      `ScrubCover.charged,
      `ScrubCover.found,
      `ScrubCover.position,
      `ScrubCover.running,
      `ScrubCover.single,
      `ScrubCover.installed,
      `ScrubCover.registers,
      `ScrubCover.permitted,
      `ScrubCover.values] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ScrubCover

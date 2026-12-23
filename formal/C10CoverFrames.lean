/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverEdges

/-! Recover the published operands at the last service boundary and
identify the transfer with the previously checked guest payment. -/
namespace CoverState
open SoraSwap
open GuestCover (guest payment)
open CoverPayment hiding packet capture scope
open CodeC10ReservePacket (capture Packet)
open CodeC10ReserveFunding (matchesSender)
open IdentifierSamples (profile)
set_option Elab.async false
set_option maxRecDepth 1200
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 512

open CodeC10StateTrace (trace)

theorem checkedRoute : CodeC10ReserveTrace.check guest = some edges := by
  have got : trace guest = some edges := (Option.some_get _).symm
  have named : guest.source.name = "cover.policy_manager.fund_reserve" := by decide +kernel
  have count : guest.steps = 127 := by decide +kernel
  simp [CodeC10ReserveTrace.check,guard,complete,layout,named,count,got,
    sequence,conditions,sent,recorded]

open CodeC10ReservePacket (slot window scope load)
open CodeC10StateTrace (visit)
open GuestCover (event atTransfer)

theorem reached : edge.before = atTransfer ∧ window edge = event.window := by
  have hit : edges[14]? = some edge := (Option.some_get _).symm
  have ok := CodeC10ReserveTrace.route checkedRoute
  obtain ⟨x,h,cut,id,atX,_⟩ := CodeC10ReserveTrace.transfer ok
  have equal := Option.some.inj (hit.symm.trans h)
  rw [equal]
  have before := atX.before
  rw [cut] at before
  have got := (CodeC10StateTrace.exactTrace ok.collected).2.2.2.2 complete
  rw [GuestCover.single] at got
  have inside : visit x ∈ edges.map visit := List.mem_map.mpr ⟨_,List.mem_of_getElem? h,rfl⟩
  have relevant : CodeC10GuestCalls.relevant (visit x) := by
    change CodeC10Image.subjects.contains x.id = true
    rw [id]; decide
  have unique := List.mem_filter.mpr ⟨inside,relevant⟩
  rw [← Option.some.inj got,List.mem_singleton] at unique
  exact ⟨Option.some.inj (before.symm.trans (Option.some_get _).symm),
    congrArg (fun v => (CodeC10PrincipalTree.Visit.mk guest v).window) unique⟩

theorem frame : scope guest GuestPrincipal.mask edge = GuestCover.actual := by
  simp only [scope,GuestCover.actual,CodeC10PrincipalBatch.frame,event,GuestCover.mask,reached.1]

theorem issued : CodeC10ReservePacket.actual guest GuestPrincipal.mask reader edge =
    some payment.op := by
  unfold CodeC10ReservePacket.actual
  rw [frame,reached.2]
  have ctx : reader = GuestCover.ctx := by
    simp only [reader,CodeC10PrincipalValue.context,resolution,GuestCover.ctx,chain]
  rw [ctx,GuestCover.paid]
  rfl

private theorem raw {v : CodeC10HostFrame.Word} {bs : SigningFiles.Bytes} {i : Nat}
    (ptr : event.window.regs i = v) (ok : GuestPrincipal.wire GuestCover.actual v = some bs) :
    slot edge i = some bs := by
  simp only [GuestPrincipal.wire,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,hit,_,_,rfl⟩ := ok
  change CodeC10ArgumentBytes.envelope edge.before.space.mem ((window edge).regs i).toNat = _
  rw [reached.2,ptr,reached.1]
  simp only [GuestCover.actual,CodeC10PrincipalBatch.frame] at hit
  exact hit

theorem loaded : load edge = some packet := by
  have regs := GuestCover.registers
  simp only [CodePublish.frame,show ¬(0x2c = (0x22 : Nat) ∨ 0x2c = (0x23 : Nat)) by decide, ite_false] at regs
  simp only [List.cons.injEq] at regs
  obtain ⟨a,b,c,d,_⟩ := regs
  have src := raw (i := 10) a GuestCover.sender
  have dst := raw (i := 11) b GuestCover.receiver
  have coin := raw (i := 12) c GuestCover.asset
  have qty := raw (i := 13) d GuestCover.quantity
  simp only [load,src,dst,coin,qty,bind,pure,Option.bind_some]
  rfl

private theorem collected {j : CodeC10GuestCalls.Invocation} {es} {x : CodeC10StateTrace.Edge}
    {m : CodeC10PrincipalBatch.Policy} {c : CodeC10PrincipalValue.Context 2} {op} {p : Packet}
    (route : CodeC10ReserveTrace.check j = some es) (hit : es[14]? = some x)
    (bytes : load x = some p)
    (args : CodeC10ArgumentStart.arguments j.regs j.mem = some [p.amount])
    (out : CodeC10ReservePacket.actual j m c x = some op) :
    capture j m c op = some p := by simp [capture,route,hit,bytes,args,out,guard]

set_option maxRecDepth 65536 in
theorem entry : CodeC10ArgumentStart.arguments guest.regs guest.mem = some [packet.amount] :=
  by decide +kernel

theorem transferred :
    capture guest GuestPrincipal.mask reader payment.op = some packet :=
  collected checkedRoute (Option.some_get _).symm loaded entry issued

variable {s t : Ledger.State 2} {allow : Ledger.Admit 2}

set_option maxRecDepth 65536 in
theorem signer : matchesSender profile chain (run s allow) ticket 0 packet = true := by
  change (((IdentifierFrame.parse profile packet.source).map (Identifier.text chain) == some account) &&
    (resolution.account account == some 0)) = true
  rw [sender]
  decide +kernel

open Lean in
run_elab do
  for name in #[`CoverState.checkedRoute, `CoverState.reached, `CoverState.loaded,
      `CoverState.issued, `CoverState.transferred, `CoverState.signer] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end CoverState

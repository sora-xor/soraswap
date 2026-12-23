/- SPDX-License-Identifier: Apache-2.0 -/
import C10ScrubCover

/-! The decoder reads the same four envelopes from the reloaded guest
and issues exactly the approved reserve payment. -/
namespace ScrubTransfer
open SoraSwap
open GuestCover (payment ctx seed)
open CoverPayment (users directory chain history release selected payload exposed steps invoke)
open ScrubCover (actual visit event position permitted registers values loaded installed hostSeed
  guest launched single charged)
open OwnerCover (policy cfg)
open CodeC10ArgumentBrowser (launch unpack)
open CodeC10ArgumentSelection (start select)
open CodeC10GuestCalls (Invocation)
open IdentifierSamples (profile)
open CodeC10PrincipalFrame (Frame issue decoder)
open CodeC10HostFrame (Word Bank visible decode Decoder)
open CodeC10PrincipalChecks (move)
open GuestPrincipal (wire)
set_option Elab.async false
set_option maxRecDepth 600
set_option maxHeartbeats 800000

private theorem sameRequest {a e : CodeC10ArgumentBrowser.Seed}
    (name : e.source = a.source) (root : e.root = a.root)
    (file : e.ctx.image = a.ctx.image) (s : Ledger.State 2) (xs : List (MultiSigner.Step users 2)) :
    select profile chain directory e (PostedHistory.posted s xs) (MultiSigner.events xs) =
      select profile chain directory a (PostedHistory.posted s xs) (MultiSigner.events xs) := by
  rcases a with ⟨source,⟨image,gas,host⟩,entry,steps,cursor,regs,mem⟩
  rcases e with ⟨src,⟨im,g,h⟩,rt,n,c,b,m⟩
  dsimp only at name root file
  subst src rt im
  rfl

private theorem beginAt {e : CodeC10ArgumentBrowser.Seed} {s : Ledger.State 2}
    {xs : List (MultiSigner.Step users 2)} {bs : List UInt8} {c : CallFrame.Call} {j : Invocation}
    (picked : select profile chain directory e (PostedHistory.posted s xs) (MultiSigner.events xs) = some bs)
    (read : unpack bs = some c) (created : launch e c.arguments = some j) :
    start profile chain directory e s xs = some j := by
  rw [start,picked]
  simp only [bind,Option.bind_some,read,created]

private theorem selectAfter {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    {e : CodeC10ArgumentBrowser.Seed} {j : Invocation}
    (name : e.source = seed.source) (root : e.root = seed.root)
    (context : e.ctx = seed.ctx)
    (built : launch (CodeC10OwnerTree.seed policy e) CoverPayment.call.arguments = some j)
    (ok : Ledger.run allow s [payment.op] = some t) :
    start profile chain directory (CodeC10OwnerTree.seed policy e) s (steps allow) = some j := by
  have file : e.ctx.image = seed.ctx.image := congrArg CodeC10Guest.Context.image context
  apply beginAt (bs := payload) _ exposed built
  rw [sameRequest (a := seed) (e := CodeC10OwnerTree.seed policy e) name root file]
  rw [history,release,ok,Option.isSome_some,ite_eq_left rfl]
  exact selected allow

theorem submitted {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    (ok : Ledger.run allow s [payment.op] = some t) :
    start profile chain directory hostSeed s (steps allow) = some guest :=
  selectAfter (e := loaded) (j := guest) (installed 0).origin.1 (installed 0).origin.2.2.1
    (installed 0).origin.2.1 launched ok

theorem paymentStep {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10OwnerJournal.At cfg guest visit ∧ CodeC10OwnerEvidence.History cfg guest := by
  obtain ⟨limited,zero⟩ := CodeC10OwnerTree.selected (policy := policy) (e := loaded) (submitted ok)
  have proof := CodeC10OwnerJournal.verified limited charged
  refine ⟨?_,CodeC10OwnerEvidence.history proof zero⟩
  obtain ⟨_,_,_,_,_,sites⟩ := proof
  exact sites [visit] single visit List.mem_cons_self


theorem meaning {a : Frame} {b : Bank} {w : Word} :
    (decoder ctx a b).read w = (wire a w).bind (CodeC10PrincipalValue.interpret ctx) := by
  simp only [decoder,CodeC10PrincipalValue.read,wire,bind,pure,Option.bind_assoc,Option.bind_some]

theorem sameTransfer (a z : Frame) (u v : CodeC10GuestQueue.Window)
    (id : u.id = 0x2c) (other : v.id = 0x2c)
    (saw : visible (decoder ctx a u.regs) 0x2c)
    (seen : visible (decoder ctx z v.regs) 0x2c)
    (first : CodePublish.frame 0x2c u.regs = CodePublish.frame 0x2c (move 0).regs)
    (second : CodePublish.frame 0x2c v.regs = CodePublish.frame 0x2c (move 0).regs)
    (same : wire a 0x200100 = wire z 0x200100 ∧ wire a 0x200200 = wire z 0x200200 ∧
      wire a 0x200000 = wire z 0x200000 ∧ wire a 0x110000 = wire z 0x110000) :
    issue ctx a u = issue ctx z v := by
  have left : decode (decoder ctx a u.regs) 0x2c u.regs =
      decode (decoder ctx a u.regs) 0x2c (move 0).regs :=
    CodeC10GuestAssets.window (op := .transfer) first
  have right : decode (decoder ctx z v.regs) 0x2c v.regs =
      decode (decoder ctx z v.regs) 0x2c (move 0).regs :=
    CodeC10GuestAssets.window (op := .transfer) second
  have ten : (move 0).regs 10 = 0x200100 := rfl
  have eleven : (move 0).regs 11 = 0x200200 := rfl
  have twelve : (move 0).regs 12 = 0x200000 := rfl
  have thirteen : (move 0).regs 13 = 0x110000 := rfl
  have fourteen : (move 0).regs 14 = 0 := rfl
  rw [issue,issue,id,other,left,right]
  simp only [decode,saw,seen,Decoder.account,Decoder.asset,Decoder.amount,Decoder.space,
    ten,eleven,twelve,thirteen,fourteen,↓reduceIte,meaning,same.1,same.2.1,same.2.2.1,same.2.2.2]

theorem paid : issue ctx actual event.window = some payment := by
  have lookup (j : Invocation) (v : CodeC10GuestHistory.Occurrence) (ok : v.id = 0x2c) :
      (CodeC10PrincipalTree.Visit.mk j v).window.id = 0x2c := ok
  have id : event.window.id = 0x2c := lookup guest visit position.2.2
  exact (sameTransfer actual GuestCover.actual event.window GuestCover.event.window id
    GuestCover.identifier permitted GuestCover.publicSlots registers GuestCover.registers values).trans
      GuestCover.paid

open Lean in
run_elab do
  for name in #[`ScrubTransfer.submitted,
      `ScrubTransfer.paymentStep,
      `ScrubTransfer.meaning,
      `ScrubTransfer.sameTransfer,
      `ScrubTransfer.paid] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ScrubTransfer

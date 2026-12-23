/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverExamples
import C10PriceExamples

/-! Price the launched cover guest and join its receipt to the caller's
ledger admission decision. Host replies and retained sizes are synthetic. -/
namespace GuestCover
open SoraSwap
open GuestChildren (env)
open CodeC10PriceReceipt (verify)
open CodeC10PriceReplay (run)
open CodeC10PricePlan (make walk)
open CodeC10PriceDebit (Reading evaluate)
open CodeC10PriceSchedule (check schedule production)
open CodeC10PrincipalFrame (decoder)
open CodeC10DeliveryPacket (state)
open CodeC10PrincipalChecks (stop)
set_option Elab.async false

private theorem plan : make env 1 guest [] [] [] [] = some (.write event .done) := by
  simp only [make,single,Option.bind_some,walk,position.2.2,show (0x2c : Nat) ≠ 0xa9 by decide,↓reduceIte]
  rfl

theorem cut : state event.guest event.event.cut = some atTransfer := by
  have fromVisit (j : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence)
      (ok : state j v.cut = some atTransfer) :
      let a : CodeC10PrincipalTree.Visit := ⟨j,v⟩
      state a.guest a.event.cut = some atTransfer := ok
  have seen : state guest visit.cut = some atTransfer := by
    rw [position.1]
    exact (Option.some_get _).symm
  exact fromVisit guest visit seen

private theorem price : check ctx actual event.window = some ⟨180,180⟩ := by
  simp only [check,paid,bind,pure,Option.bind_some,schedule,identifier]
  rfl

private theorem factor (m : Reading) :
    evaluate ctx event m = (check ctx (CodeC10PrincipalBatch.frame event m.policy atTransfer)
      event.window).map (CodeC10PriceDebit.Payment.mk m.before) := by
  have reduce (a : CodeC10PrincipalTree.Visit) (s : CodeC10Guest.State)
      (got : state a.guest a.event.cut = some s) :
      evaluate ctx a m = (check ctx (CodeC10PrincipalBatch.frame a m.policy s) a.window).map
        (CodeC10PriceDebit.Payment.mk m.before) := by
    simp only [evaluate,got,bind,pure,Option.bind_some]
    cases check ctx (CodeC10PrincipalBatch.frame a m.policy s) a.window <;> rfl
  exact reduce event atTransfer cut

private theorem reading (before : Nat) :
    evaluate ctx event ⟨mask,before⟩ = some ⟨before,⟨180,180⟩⟩ :=
  (factor ⟨mask,before⟩).trans (congrArg (Option.map (CodeC10PriceDebit.Payment.mk before)) price)

private theorem direct (ms : List Reading) :
    verify ctx env 1 guest [] [] [] [] ms = (do
      let (payments,[]) ← run ctx (.write event .done) 1875000 0 ms | none
      return payments) := by
  rw [verify,plan,gas]
  rfl

private theorem limit : event.guest.ctx.gas = 1875000 := by
  simp only [event,gas]

theorem funded :
    verify ctx env 1 guest [] [] [] [] [⟨mask,185⟩] = some [⟨185,⟨180,180⟩⟩] := by
  simp only [direct,run,reading,limit]
  rfl

theorem rejected :
    verify ctx env 1 guest [] [] [] [] [⟨mask,184⟩] = none ∧
    verify ctx env 1 guest [] [] [] [] [] = none ∧
    verify ctx env 1 guest [] [] [] [] [⟨mask,185⟩,⟨mask,185⟩] = none ∧
    verify ctx env 1 guest [] [] [] [] [⟨mask,1875001⟩] = none := by
  simp only [direct,run,reading,limit]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem recorded (j : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence)
    (closed : CodeC10GuestTree.Closed compiled bundle targetCalls j [] [⟨[],CodeC10GuestCalls.place j v⟩])
    (ok : verify ctx env 1 j [] [] [] [] [⟨mask,185⟩] = some [⟨185,⟨180,180⟩⟩]) :
    CodeC10PriceReceipt.Certified ctx 1 j [] [] [] [⟨mask,185⟩] [⟨185,⟨180,180⟩⟩]
      [CodeC10PrincipalTree.Visit.window ⟨j,v⟩] :=
  CodeC10PriceReceipt.certified (env := env) closed ok

theorem certificate :
    CodeC10PriceReceipt.Certified ctx 1 guest [] [] [] [⟨mask,185⟩] [⟨185,⟨180,180⟩⟩] [event.window] :=
  recorded guest visit journal.1 funded

open CodeC10HostFrame (Decoder decode)
open CodeC10GuestQueue (Settings Window reads send replay)
open GuestPrices (fees queue)

def reader := decoder ctx actual event.window.regs

def settings (d : Decoder 2) : Settings 2 := ⟨d,⟨0,some ⟨1,1⟩,some 7⟩⟩

def settle (allow : Ledger.Admit 2) (s : Ledger.State 2) :=
  CodeC10GuestLedger.settle (some fun _ => some .global) (production fees) allow
    queue s [event.window] [settings reader]

private theorem instruction : decode reader event.window.id event.window.regs = some payment := paid

theorem decoded : reads [event.window] [settings reader] = some [payment] := by
  simp only [reads,settings,instruction]
  rfl

private theorem retained (w : Window) (d : Decoder 2) (ok : decode d w.id w.regs = some payment) :
    ∃ q, replay (some fun _ => some .global) (production fees) queue [w] [settings d] =
      some (q,[180]) := by
  simp only [replay,send,settings,ok]
  exact ⟨_,rfl⟩

variable {allow : Ledger.Admit 2} {s t : Ledger.State 2}

theorem settlement (ok : Ledger.run allow s [payment.op] = some t) :
    ∃ out, settle allow s = some out ∧ out.ledger = t ∧ out.charges = [180] ∧
      CodeC10PriceReceipt.cost out.charges [] [] ≤ guest.ctx.gas := by
  obtain ⟨q,queued⟩ := retained event.window reader instruction
  let out : CodeC10GuestLedger.Receipt 2 := ⟨q,[180],[payment],t⟩
  have done : settle allow s = some out :=
    CodeC10GuestLedger.accepted.mpr ⟨decoded,rfl,queued,ok⟩
  have valid : CodeC10Queue.Valid CodeC10HostQueue.change queue.queued := CodeC10Queue.initial _
  have joined := CodeC10PriceReceipt.joined certificate (CodeC10GuestLedger.sound valid done)
  exact ⟨out,done,rfl,joined.1.symm,joined.2⟩

theorem refusal (bad : Ledger.run allow s [payment.op] = none) : settle allow s = none := by
  cases result : settle allow s with
  | none => rfl
  | some out =>
    obtain ⟨req,_,_,applied⟩ := CodeC10GuestLedger.accepted.mp result
    rw [Option.some.inj (req.symm.trans decoded),List.map_cons,List.map_nil,bad] at applied
    cases applied

def marked := {mask with labels := [⟨stop-1,stop⟩]}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem hidden :
    CodeC10HostFrame.visible (decoder ctx (CodeC10PrincipalBatch.frame event marked atTransfer)
      event.window.regs) 0x2c = false := by decide +kernel

private theorem denied (a : CodeC10PrincipalFrame.Frame) (w : CodeC10GuestQueue.Window)
    (id : w.id = 0x2c) (blocked : CodeC10HostFrame.visible (decoder ctx a w.regs) 0x2c = false) :
    check ctx a w = none := by
  have no : CodeC10PrincipalFrame.issue ctx a w = none := by
    simp [CodeC10PrincipalFrame.issue,CodeC10HostFrame.decode,id,blocked,guard]
  rw [check,no]
  rfl

theorem protectedByte :
    verify ctx env 1 guest [] [] [] [] [⟨marked,185⟩] = none := by
  have refused : evaluate ctx event ⟨marked,185⟩ = none :=
    (factor ⟨marked,185⟩).trans (congrArg (Option.map (CodeC10PriceDebit.Payment.mk 185))
      (denied (CodeC10PrincipalBatch.frame event marked atTransfer) event.window identifier hidden))
  simp only [direct,run,refused]
  rfl

-- A valid 0.24 record enters the writer but cannot satisfy its 0.25
-- service transcript. Supplying the correct transfer budget cannot fix it.
def wrongRecord := EntryRecord.record (EntrySchema.hash GuestArguments.params)
  [NumericFrame.envelope ⟨.quantity,24,2⟩]

def other := CodeC10ArgumentBrowser.launch seed (some wrongRecord)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem different : other.isSome ∧ (other.bind CodeC10GuestCalls.Invocation.calls).isNone :=
  by decide +kernel

theorem incorrect :
    (other.bind fun j => verify ctx env 1 j [] [] [] [] [⟨mask,185⟩]) = none := by
  have noCalls (x : Option CodeC10GuestCalls.Invocation)
      (ok : (x.bind CodeC10GuestCalls.Invocation.calls).isNone) :
      (x.bind fun j => verify ctx env 1 j [] [] [] [] [⟨mask,185⟩]) = none := by
    cases x with
    | none => rfl
    | some j =>
      have empty : j.calls = none := Option.isNone_iff_eq_none.mp ok
      simp [verify,make,empty,guard]
  exact noCalls other different.2

end GuestCover

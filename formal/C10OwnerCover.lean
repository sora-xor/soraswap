/- SPDX-License-Identifier: Apache-2.0 -/
import C10OwnerReceipts
import C10CoverOutput

/-! Apply the memory checker to the signed 0.25 reserve example. The
existing host reads exactly 85 amount bytes on the two guarded paths
and the initial identity envelopes do not touch OUTPUT. -/
namespace OwnerCover
open SoraSwap
open CoverPayment
open GuestCover (seed guest payment observation visit)
open CodeC10OwnerPort (Limited mask)
open CodeC10OwnerMachine (Limits)
open CodeC10OwnerTree (Policy)
open CodeC10MemoryPort (ReadPort)
open IdentifierSamples (profile)
open IdentifierFrame (envelope)
open CodeC10PrincipalChecks (user coin)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def cfg : Limits := ⟨0x50000,0x50000⟩
def policy : Policy := fun _ => cfg
def regions := CodeC10OwnerMachine.layout cfg seed.ctx

theorem validMap : CodeC10OwnerMap.Valid regions := by
  decide +kernel

theorem amount (port : ReadPort) :
    GuestArguments.readAmount (mask regions port) 0x110000 =
    GuestArguments.readAmount port 0x110000 := by
  have same : ∀ xs : List Nat, (∀ i ∈ xs, i < 85) →
      xs.mapM (fun i => mask regions port (0x110000+i)) =
      xs.mapM (fun i => port (0x110000+i)) := by
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons i xs ih =>
      intro bound
      have hi := bound i List.mem_cons_self
      have hit : CodeC10OwnerMap.allow regions ⟨0x110000+i,0x110000+i+1⟩ false := by
        apply CodeC10OwnerMap.heap validMap (by dsimp; omega) (by dsimp; omega)
        change 0x110000+i+1 ≤ 0x100000 + 0x50000
        omega
      have eq : mask regions port (0x110000+i) = port (0x110000+i) := by rw [mask,ite_eq_left hit]
      simp only [List.mapM_cons,eq,ih (fun k mem => bound k (List.mem_cons_of_mem i mem))]
  unfold GuestArguments.readAmount
  rw [same _ (fun _ h => List.mem_range.mp h)]

theorem limited : Limited regions seed.ctx := by
  intro n id b port
  change GuestCover.answers n id b (mask regions port) = GuestCover.answers n id b port
  unfold GuestCover.answers
  by_cases point : b 10 = 0x110000
  · have base : (b 10).toNat = 0x110000 := by rw [point]; rfl
    simp only [base,amount]
    rfl
  · simp only [point,false_and]
    rfl

theorem clean : CodeC10OwnerReset.reset seed.mem = seed.mem := by
  funext i
  rw [CodeC10OwnerReset.reset]
  split
  · rename_i cell
    have above : 0x210000 ≤ i := by
      simp [CodeC10Region.inside,CodeC10OwnerCursor.output] at cell
      exact of_decide_eq_true cell.1
    have a : (envelope coin).length ≤ 256 := by decide +kernel
    have b : (envelope GuestCover.senderId).length ≤ 256 := by decide +kernel
    have c : (envelope (user 18)).length ≤ 256 := by decide +kernel
    simp only [GuestCover.seed,CodeC10ArgumentHeap.copy]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · rfl

theorem unchanged : CodeC10OwnerTree.seed policy seed = seed := by
  have ctx : CodeC10OwnerPort.guarded regions seed.ctx = seed.ctx := by
    unfold CodeC10OwnerPort.guarded
    rw [show (fun n id b port => seed.ctx.host n id b (mask regions port)) = seed.ctx.host
      from funext fun n => funext fun id => funext fun b => funext fun port => limited n id b port]
  change {seed with ctx := CodeC10OwnerPort.guarded regions seed.ctx, mem := CodeC10OwnerReset.reset seed.mem} = seed
  rw [ctx,clean]

theorem completed : CodeC10OwnerTree.check policy 1 guest output = true := by
  decide +kernel

theorem checked : CodeC10OwnerCursors.check policy 1 guest output [reading] := by
  rw [CodeC10OwnerCursors.check,CodeC10PrincipalTree.collect,GuestCover.single]
  decide +kernel

def cursor (a : Nat) : CodeC10PriceDebit.Reading := {reading with policy := {reading.policy with heap := a}}

theorem outside : CodeC10OwnerCursors.check policy 1 guest output [cursor 0x150001] = false := by
  rw [CodeC10OwnerCursors.check,CodeC10PrincipalTree.collect,GuestCover.single]
  decide +kernel

theorem truncated : CodeC10OwnerCursors.check policy 1 guest output [cursor 0x14ffff] = false := by
  rw [CodeC10OwnerCursors.check,CodeC10PrincipalTree.collect,GuestCover.single]
  decide +kernel

open NativeC10Privacy (View)
variable {s t : Ledger.State 2} {allow : Ledger.Admit 2} {tr : View 2}

theorem admitted (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10OwnerTree.Restricted policy guest := by
  have start := CoverPayment.launched ok
  rw [← unchanged] at start
  exact CodeC10OwnerTree.selected start

theorem paymentStep (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10OwnerJournal.At cfg guest visit ∧ CodeC10OwnerEvidence.History cfg guest := by
  obtain ⟨limited,clean⟩ := admitted ok
  have result : (CodeC10OwnerJournal.done cfg guest).isSome := by
    have go := completed
    rw [CodeC10OwnerTree.check,Bool.and_eq_true] at go
    exact go.1
  have proof := CodeC10OwnerJournal.verified limited result
  refine ⟨?_,CodeC10OwnerEvidence.history proof clean⟩
  obtain ⟨_,_,_,_,_,sites⟩ := proof
  exact sites _ GuestCover.single _ List.mem_cons_self

open GuestChildren (env)
open CodeC10PriceSchedule (production)
variable {codes : List Nat} {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
    {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
    {enc : NativeOwnerRules.Encoding} {layout : NativeScale.Layout 2}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {w : NativeProgram.Store} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing 2} {q : CodeC10HostQueue.State 2}

theorem publishedResponse (ok : Ledger.run allow s [payment.op] = some t)
    (valid : CodeC10Queue.Valid CodeC10HostQueue.change q.queued) (caller : 0 = i.caller.id)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names literals guest output.principals
      (run s allow) [host observation] tr = true) :
    OwnerReceipts.publish policy profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr auditPlan = some shown := by
  obtain ⟨rows,prices,log,success⟩ := gateView ok valid gate
  have tags : [stamped.origin] = tr.host.rows.map CodeC10HostQueue.Effect.origin := by
    rw [rows]; rfl
  apply OwnerReceipts.accepted.mpr
  rw [unchanged,CodeC10OwnerTree.wrap]
  exact ⟨_,_,(fromRetained ok).mpr ⟨⟨tags,caller⟩,gate⟩,completed,checked,exactOutput ok prices success⟩

theorem refusedResponse (bad : Ledger.run allow s [payment.op] = none) :
    OwnerReceipts.publish policy profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr auditPlan = none := by
  cases h : OwnerReceipts.publish policy profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr auditPlan with
  | none => rfl
  | some raw =>
    obtain ⟨xs,a,ran,_,_,render⟩ := OwnerReceipts.accepted.mp h
    rw [unchanged,CodeC10OwnerTree.wrap] at ran
    have pass := NativeC10ReceiptOutput.accepted.mpr ⟨xs,a,ran,render⟩
    rw [CoverPayment.refusedResponse bad] at pass
    contradiction

open Lean in
run_elab do
  for name in #[`OwnerCover.validMap,
      `OwnerCover.amount,
      `OwnerCover.limited,
      `OwnerCover.clean,
      `OwnerCover.unchanged,
      `OwnerCover.completed,
      `OwnerCover.checked,
      `OwnerCover.outside,
      `OwnerCover.truncated,
      `OwnerCover.admitted,
      `OwnerCover.paymentStep,
      `OwnerCover.publishedResponse,
      `OwnerCover.refusedResponse] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end OwnerCover

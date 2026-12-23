/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xSettlement

/-! Match the caller's decoded return cells to the reached asset writer. -/
namespace SoraSwap.CodeC10N3xDelivery
open CodeC10Policy (Loaded)
open CodeC10Memory (Word Image lift)
open CodeC10N3xChecks (Certified)
open CodeC10N3xRuntime (Host)
open CodeC10N3xReplay (quote)
open CodeC10N3xHandoff (observed Locals)
open CodeC10N3xSettlement (Runtime settle)
open CodeC10N3xAmounts (Selection Exit Handoff method card Reads)
open CodeC10N3xCompute (calculate meaning)
open CodeC10N3xPlan (Attempt applyPlan)
open CodeQuoteEval (Scales)
open CodeQuoteCalls (Slot Log)
open CodeQuoteBinding (ticket)
open CodeQuoteDelivery (amount operation extra)
open CodeC10Origin (start)
open CodePublicFrame (Names render)
open N3xExecution.Projection (Config Book Plan)

variable {n : Nat} {x : Loaded} {c : Config n} {book : Book} {sc : Nat → Option Nat}
  {a : Attempt n} {h : Host} {b origin : Word} {decode : Word → Option Nat} {first : Image}
  {l m : Ledger.State n} {p : Plan n} {slot : Slot} {state ret : CodeFacts.Bank} {log : Log}
  {α : Type} {alg : CodeSelection.Algebra α} {view : α → String}
  {pub : CodePublish.Primitives α} {names : Names n} {scope : String} {tmp : α}

theorem linked (ok : Certified x) (precision : Scales c sc)
    (env : Runtime h x.file c book sc a b origin decode first)
    (ran : applyPlan x.file c sc book l a = some (p,m))
    (path : Selection x slot state log) (exit : Exit x.file slot.order ret)
    (order : a.request.order = slot.order) (child : CodeFacts.Bank) :
    ∃ u v, quote h x.file slot.order origin first = some (u,v) ∧
      Handoff slot.order a.request log child ret (observed slot.order (lift v) decode)
        (meaning (calculate x.file c a.ctx book sc a.scratch a.depth a.request)) := by
  obtain ⟨_,s,u,v,actual,transfer,values⟩ := CodeC10N3xReplay.committed ok precision env.ready ran
  have locals : Locals a.request.order s decode
      (calculate x.file c a.ctx book sc a.scratch a.depth a.request) := by
    rw [CodeC10N3xPlan.execution ok.ready.prices.bodies precision] at ran
    have prep := (N3xExecution.executed.mp ran).1
    rw [CodeC10N3xCompute.agreement ok.ready.prices.bodies precision,
      (CodeC10N3xAmounts.accepted prep).1]
    exact fun k lt => (congrArg decode (transfer.cells k lt).2.2.symm).trans (values k lt)
  rw [order] at actual transfer locals
  exact ⟨u,v,actual,CodeC10N3xHandoff.handoff (ok.ready.prices.amounts slot) path exit transfer locals⟩

theorem delivered (ok : Certified x) (precision : Scales c sc)
    (env : Runtime h x.file c book sc a b origin decode first)
    (ran : settle h x.file c book l a origin decode first = some (p,m))
    (path : Selection x slot state log)
    (order : a.request.order = slot.order)
    (user : CodeC10Authority.Run (CodeC10Image.text x.file) (method slot.order) alg.authority
      (start (card slot)) (alg.reg (method slot.order).reg) tmp)
    (reads : ∀ before after, quote h x.file slot.order origin first = some (before,after) →
      Reads x state (observed slot.order (lift after) decode) alg view names c a.ctx.actor scope)
    (keep : CodeDelivery.Preserves (card slot) alg pub view)
    (live : 0 < amount slot (ticket c book a.request)) :
    Ledger.run a.ctx.auth l p.ops = some m ∧
    (ticket c book a.request)[slot.index]? = some (amount slot (ticket c book a.request)) ∧
    operation c a.ctx.actor slot (ticket c book a.request) ∈ p.ops ∧
    ∃ packet, CodeC10Visible.observe x.file (card slot) alg pub view = some (packet,packet) ∧
      ((card slot).op,some packet) =
        render names (operation c a.ctx.actor slot (ticket c book a.request)) (extra scope slot) := by
  rw [CodeC10N3xSettlement.execution ok precision env,
    ← CodeC10N3xPlan.execution (a := a) ok.ready.prices.bodies precision] at ran
  obtain ⟨child,input⟩ := (ok.ready.prices.amounts slot).child.front.2
  obtain ⟨ret,exit⟩ := (ok.ready.prices.amounts slot).child.back.2
  obtain ⟨u,v,back,hand⟩ := linked ok precision env ran path exit order child
  exact CodeC10N3xPlan.delivered ok.ready.prices precision ran path input exit order hand user
    (reads u v back) keep live

end SoraSwap.CodeC10N3xDelivery

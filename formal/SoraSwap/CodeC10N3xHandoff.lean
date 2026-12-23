/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xTable

/-!
Run both sides of the actual call, using the decoded image windows.
The interior supplies the handles in the designated locals. No equality
of caller and callee buffers, slot values or return pointers is assumed.
-/
namespace SoraSwap.CodeC10N3xHandoff
open CodeC10Image (File)
open CodeC10Policy (Loaded)
open CodeC10Memory (Word State aligned execute setReg run)
open CodeC10N3xABI (Certified Checked read beginPC setup prologue epilogue copy regs)
open CodeC10N3xAmounts (target callPC retPC inputsReady writesBegin method Handoff result
  Selection Exit Enter tag)
open CodeC10N3xStack (enter caller link table argument arguments Parked)
open CodeC10N3xTable (output copied words localWord atSlot)
open CodeC10N3xBody (span)
open CodeQuoteCalls (Slot Order Log)
open CodeQuotePlan (Request)
open N3xExecution.Projection (Config Context Book Plan prepare)

def front (f : File) (o : Order) (origin : Word) (s : State) : Option State := do
  let a ← execute f (beginPC o) (callPC o) s
  guard (read f (callPC o) = some (.jal 1 ((target o : Int) - callPC o)))
  execute f (target o) (inputsReady o) (setReg a 1 (link origin o))

def back (f : File) (o : Order) (origin : Word) (t : State) : Option (State × State) := do
  let u ← execute f (writesBegin o) (retPC o) t
  guard (read f (retPC o) = some (.immediate 0x48 0 1 0) ∧ u.reg 1 = link origin o)
  let v ← execute f (callPC o + 1) (CodeC10N3xAmounts.copied o) u
  return (u,v)

/-- Entry is immediately after the permission check. The base denotes
the low address of the private frame, with the caller above it. -/
structure Start (o : Order) (b : Word) (s : State) : Prop where
  stack : s.reg 31 = caller o b
  aligned : CodeC10Memory.aligned b = true
  valid : s.valid = true
  fits : b.toNat + span o ≤ 2^64

variable {f : File} {o : Order} {origin b : Word} {s t u v : State}

theorem opens (ok : Checked f o) (origin : Word) (s : State) :
    front f o origin s = some (enter o origin s) := by
  obtain ⟨a,jump,first,_⟩ := ok.blocks
  simp [front,execute,guard,a,jump,first,enter]

theorem closes (ok : Checked f o) (eq : (run t (epilogue o)).reg 1 = link origin o) :
    back f o origin t = some (run t (epilogue o),run (run t (epilogue o)) (copy o)) := by
  obtain ⟨_,_,_,last,ret,tail⟩ := ok.blocks
  simp [back,execute,guard,last,ret,tail,eq]

structure Transfer (o : Order) (b origin : Word) (s t u v : State) : Prop where
  returnPC : u.reg 1 = link origin o
  stack : u.reg 31 = caller o b ∧ v.reg 31 = caller o b
  width : u.reg 10 = table o b ∧ u.reg 11 = BitVec.ofNat 64 o.size
  valid : u.valid = true ∧ v.valid = true
  restored : regs.map u.reg = regs.map s.reg ∧ v.reg (method o).reg = s.reg (method o).reg
  cells : ∀ k < o.size, output o b u k = localWord o t k ∧
    output o b v k = localWord o t k ∧ copied o v k = localWord o t k

def Body (f : File) (o : Order) (b origin : Word) (s t : State) :=
  CodeC10N3xBody.Run f o b (enter o origin s) (writesBegin o) t

theorem transfer (ok : Checked f o) (start : Start o b s) (body : Body f o b origin s t) :
    ∃ u v, back f o origin t = some (u,v) ∧ Transfer o b origin s t u v := by
  obtain ⟨entry,park⟩ := CodeC10N3xStack.enterFrame (origin := origin)
    start.stack start.valid start.aligned start.fits
  obtain ⟨state,_,stable⟩ := CodeC10N3xBody.preserved ok entry body
  have kept := park.keep stable
  obtain ⟨sp,pc,addr,width,valid,written⟩ := CodeC10N3xTable.returned kept state
  obtain ⟨clean,stack,dest,same⟩ := CodeC10N3xTable.copies sp valid start.aligned
  refine ⟨_,_,closes ok pc,pc,⟨sp,stack⟩,⟨addr,width⟩,⟨valid,clean⟩,
    CodeC10N3xTable.restored kept state,fun k lt => ?_⟩
  exact ⟨atSlot written lt,atSlot (same.trans written) lt,atSlot (dest.trans written) lt⟩

open CodeC10Memory (Image Models replay lift lifted simulation)
open CodeC10N3xABI (window)

def frontBytes (f : File) (o : Order) (origin : Word) (z : Image) : Option Image := do
  let a ← (window f (beginPC o) (callPC o)).map (replay z)
  guard (read f (callPC o) = some (.jal 1 ((target o : Int) - callPC o)))
  (window f (target o) (inputsReady o)).map
    (replay (CodeC10Memory.move a 1 (link origin o)))

def backBytes (f : File) (o : Order) (origin : Word) (z : Image) : Option (Image × Image) := do
  let a ← (window f (writesBegin o) (retPC o)).map (replay z)
  guard (read f (retPC o) = some (.immediate 0x48 0 1 0) ∧ a.reg 1 = link origin o)
  let a' ← (window f (callPC o+1) (CodeC10N3xAmounts.copied o)).map (replay a)
  return (a,a')

variable {z : Image}

theorem argumentsIn (ok : Checked f o) (start : Start o b (lift z)) (origin : Word) :
    ∃ a, frontBytes f o origin z = some a ∧ Models (enter o origin (lift z)) a ∧
      arguments o (lift a) = (List.range o.count).map (argument o (lift z)) := by
  have clean := (CodeC10N3xStack.start (origin := origin) start.stack start.valid start.aligned).2.1
  have valid := CodeC10Memory.run_valid (prologue o) clean
  have first := simulation (lifted z) (ops := setup o) valid
  have reg : Models (setReg (run (lift z) (setup o)) 1 (link origin o))
      (CodeC10Memory.move (replay z (setup o)) 1 (link origin o)) :=
    ⟨by simp [setReg,CodeC10Memory.move,first.1],first.2⟩
  have second := simulation reg (ops := prologue o) clean
  obtain ⟨ops,jump,ops',_⟩ := ok.blocks
  refine ⟨_,?_,second,?_⟩
  · simp [frontBytes,ops,jump,ops',guard]
  · rw [← CodeC10N3xStack.supplied (origin := origin) start.stack]
    unfold arguments
    apply List.map_congr_left
    intro i _
    simp only [CodeC10N3xStack.input,lift,second.1,enter]

theorem copiesAt (models : Models v z) (sp : v.reg 31 = caller o b) (base : aligned b = true) :
    ∀ k < o.size, copied o (lift z) k = copied o v k := by
  intro k _
  cases o with
  | burn => simp [copied,lift,models.1]
  | mint =>
    simp only [copied,lift,models.1]
    apply models.2
    rw [sp,caller]
    exact CodeC10Memory.alignedPtr (CodeC10Memory.alignedPtr base (by decide)) (by omega)

/-- A byte store can affect overlapping unaligned words. Agreement on
aligned words is enough to execute both return windows. -/
theorem bytesFrom (ok : Checked f o) (start : Start o b s) (body : Body f o b origin s t)
    (models : Models t z) :
    ∃ a d, backBytes f o origin z = some (a,d) ∧
      Transfer o b origin s t (lift a) (lift d) := by
  obtain ⟨u,v,complete,h⟩ := transfer ok start body
  obtain ⟨_,_,_,head,ret,tail⟩ := ok.blocks
  have same : u = run t (epilogue o) ∧ v = run u (copy o) := by
    simp only [back,execute,head,ret,tail,guard,Option.map_some,Option.bind_eq_bind,
      Option.bind_some,true_and] at complete
    split at complete
    · cases complete; exact ⟨rfl,rfl⟩
    · contradiction
  rcases same with ⟨rfl,rfl⟩
  have first := simulation models (ops := epilogue o) h.valid.1
  have last := simulation first (ops := copy o) h.valid.2
  have eq : ∀ {w : State} {m : Image}, Models w m → ∀ k,
      output o b (lift m) k = output o b w k := by
    intro w m rep k
    apply rep.2
    apply CodeC10Memory.alignedPtr
    · apply CodeC10Memory.alignedPtr
      · exact CodeC10Memory.alignedPtr start.aligned (by cases o <;> decide)
      · cases o <;> decide
    · omega
  refine ⟨replay z (epilogue o),replay (replay z (epilogue o)) (copy o),?_,?_⟩
  · simp [backBytes,head,ret,tail,guard,first.1,h.returnPC]
  refine ⟨?_,?_,?_,⟨rfl,rfl⟩,?_,fun k lt => ?_⟩
  · exact (congrFun first.1 1).trans h.returnPC
  · simpa only [lift,first.1,last.1] using h.stack
  · simpa only [lift,first.1] using h.width
  · simpa only [lift,first.1,last.1] using h.restored
  · rw [eq first,eq last,copiesAt last h.stack.2 start.aligned k lt]
    exact h.cells k lt

theorem bytes (ok : Checked f o) (start : Start o b s) (body : Body f o b origin s (lift z)) :
    ∃ a d, backBytes f o origin z = some (a,d) ∧
      Transfer o b origin s (lift z) (lift a) (lift d) := by
  exact bytesFrom ok start body (lifted z)

variable {x : Loaded} {slot : Slot} {r : Request} {log : Log}
  {state child ret : CodeFacts.Bank} {values : Option (List Nat)}
  {decode : Word → Option Nat}

/-- Decode the word after it has been copied into the caller's destination
register or stack slot. Reject unrelated result tags. -/
def observed (o : Order) (v : State) (decode : Word → Option Nat) :
    CodeFacts.Word → Option Nat
  | .result d size k args =>
    if d = target o ∧ size = o.size ∧ args = o.args ∧ k < o.size then decode (copied o v k)
    else none
  | _ => none

def Locals (o : Order) (t : State) (decode : Word → Option Nat) (values : Option (List Nat)) :=
  ∀ k < o.size, decode (localWord o t k) = values.bind (fun xs => xs[k]?)

/-- Refine the earlier abstract Handoff from the byte machine. The
interpretation is required only on pre-store locals. -/
theorem handoff (ok : CodeC10N3xAmounts.Verified x slot)
    (path : Selection x slot state log) (exit : Exit x.file slot.order ret)
    (move : Transfer slot.order b origin s t u v)
    (payloads : Locals slot.order t decode values) :
    Handoff slot.order r log child ret (observed slot.order v decode)
      (CodeC10N3xCompute.meaning values) := by
  intro _ bank _ after _ _ _ _ k lt w z callerRead calleeRead
  obtain ⟨_,actual,_,_,_,hit,_,words⟩ := (ok.path _ _ path).1.tables
  have isActual : bank = actual := (Prod.mk.inj (Option.some.inj (after.symm.trans hit))).2
  subst bank
  have wEq := Option.some.inj (callerRead.symm.trans (words k lt).1)
  have zEq := Option.some.inj (calleeRead.symm.trans ((ok.child.results _ exit).2.2 k lt).2)
  rw [wEq,zEq]
  simp only [observed,result,tag,CodeC10N3xCompute.meaning,lt,and_self,ite_true]
  rw [(move.cells k lt).2.2,payloads k lt]

open CodeC10N3xCompute (calculate)
open CodeQuoteBinding (ticket)
open CodeQuoteEval (Scales Table)
open CodeC10N3xPlan (Attempt applyPlan)
open CodeQuoteDelivery (amount operation)

variable {n : Nat} {c : Config n} {book : Book} {sc : Nat → Option Nat}
  {a : Attempt n} {l m : Ledger.State n} {p : Plan n} {startImage : Image}

def supplied (r : Request) (z : Image) (decode : Word → Option Nat) :=
  ((List.range r.order.count).map (argument r.order (lift z))).mapM decode = some r.args

/-- Successful middle computation. The input list is decoded from
the physical entry registers. Results are required at the expression
locations before the epilogue, never at the caller's destinations. -/
def Interior (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (decode : Word → Option Nat) (entryImage lastImage : Image) :=
  ∀ args, (arguments a.request.order (lift entryImage)).mapM decode = some args →
    Locals a.request.order (lift lastImage) decode (do
      let label ← CodeC10N3xCompute.roots.lookup (target a.request.order)
      CodeC10N3xCompute.run f (CodeQuoteEval.context c a.ctx book sc a.scratch)
        (a.depth+3) label args)

structure Invocation (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (decode : Word → Option Nat) (b origin : Word)
    (first last : Image) : Prop where
  entry : Start a.request.order b (lift first)
  inputs : supplied a.request first decode
  body : Body f a.request.order b origin (lift first) (lift last)
  locals : ∀ initial, frontBytes f a.request.order origin first = some initial →
    Interior f c book sc a decode initial last

theorem evaluated (ok : Certified x)
    (call : Invocation x.file c book sc a decode b origin startImage z) :
    Locals a.request.order (lift z) decode (calculate x.file c a.ctx book sc a.scratch a.depth a.request) := by
  obtain ⟨i,front,_,args⟩ := argumentsIn (ok.abi _) call.entry origin
  exact call.locals i front a.request.args (by rw [args]; exact call.inputs)

theorem linked (ok : Certified x)
    (call : Invocation x.file c book sc a decode b origin startImage z)
    (path : Selection x slot state log) (exit : Exit x.file slot.order ret)
    (order : a.request.order = slot.order) (child : CodeFacts.Bank) :
    ∃ u v, backBytes x.file slot.order origin z = some (u,v) ∧
      Transfer slot.order b origin (lift startImage) (lift z) (lift u) (lift v) ∧
      Handoff slot.order a.request log child ret (observed slot.order (lift v) decode)
        (CodeC10N3xCompute.meaning (calculate x.file c a.ctx book sc a.scratch a.depth a.request)) := by
  obtain ⟨u,v,actual,moved⟩ := bytes (ok.abi _) call.entry call.body
  have localValues := evaluated ok call
  rw [order] at actual moved localValues
  exact ⟨u,v,actual,moved,handoff (ok.ready.prices.amounts slot) path exit moved localValues⟩

theorem committed (ok : Certified x) (precision : Scales c sc)
    (call : Invocation x.file c book sc a decode b origin startImage z)
    (ran : applyPlan x.file c sc book l a = some (p,m)) :
    Ledger.run a.ctx.auth l p.ops = some m ∧
      ∃ u v, backBytes x.file a.request.order origin z = some (u,v) ∧
        Transfer a.request.order b origin (lift startImage) (lift z) (lift u) (lift v) ∧
        ∀ k < a.request.order.size,
          decode (copied a.request.order (lift v) k) = (ticket c book a.request)[k]? := by
  rw [CodeC10N3xPlan.execution ok.ready.prices.bodies precision] at ran
  obtain ⟨prep,posted⟩ := N3xExecution.executed.mp ran
  have exactValues := evaluated ok call
  rw [CodeC10N3xCompute.agreement ok.ready.prices.bodies precision,
    (CodeC10N3xAmounts.accepted prep).1] at exactValues
  obtain ⟨u,v,actual,moved⟩ := bytes (ok.abi _) call.entry call.body
  exact ⟨posted,u,v,actual,moved,fun k lt => (congrArg decode (moved.cells k lt).2.2).trans
    (exactValues k lt)⟩

open CodeC10N3xAmounts (card Reads)
open CodeQuoteDelivery (extra)
open CodeC10Origin (start)
open CodePublicFrame (Names render)

variable {α : Type} {alg : CodeSelection.Algebra α} {view : α → String}
  {pub : CodePublish.Primitives α} {names : Names n} {scope : String} {tmp : α}

/-- Deliver the operation using the machine's copied handles. The two
symbolic windows, their link and their result agreement are derived. -/
theorem delivered (ok : Certified x) (precision : Scales c sc)
    (call : Invocation x.file c book sc a decode b origin startImage z)
    (ran : applyPlan x.file c sc book l a = some (p,m))
    (path : Selection x slot state log)
    (order : a.request.order = slot.order)
    (user : CodeC10Authority.Run (CodeC10Image.text x.file) (method slot.order) alg.authority
      (start (card slot)) (alg.reg (method slot.order).reg) tmp)
    (reads : ∀ before after, backBytes x.file slot.order origin z = some (before,after) →
      Reads x state (observed slot.order (lift after) decode) alg view names c a.ctx.actor scope)
    (keep : CodeDelivery.Preserves (card slot) alg pub view)
    (live : 0 < amount slot (ticket c book a.request)) :
    Ledger.run a.ctx.auth l p.ops = some m ∧
    (ticket c book a.request)[slot.index]? = some (amount slot (ticket c book a.request)) ∧
    operation c a.ctx.actor slot (ticket c book a.request) ∈ p.ops ∧
    ∃ packet, CodeC10Visible.observe x.file (card slot) alg pub view = some (packet,packet) ∧
      ((card slot).op,some packet) =
        render names (operation c a.ctx.actor slot (ticket c book a.request)) (extra scope slot) := by
  obtain ⟨child,input⟩ := (ok.ready.prices.amounts slot).child.front.2
  obtain ⟨ret,exit⟩ := (ok.ready.prices.amounts slot).child.back.2
  obtain ⟨u,v,back,_,hand⟩ := linked ok call path exit order child
  exact CodeC10N3xPlan.delivered ok.ready.prices precision ran path input exit order hand user
    (reads u v back) keep live

/-- For two successful executions of the same request, even with
different actors, machine states, handle encodings, stack and code
addresses, the entire decoded copied table agrees. Raw handles and
other registers are outside this observation. -/
theorem independent {a' : Attempt n} {l' m' : Ledger.State n} {p' : Plan n}
    {decode' : Word → Option Nat} {b' origin' : Word} {first' last' : Image}
    (ok : Certified x) (precision : Scales c sc)
    (same : a.request = a'.request)
    (left : Invocation x.file c book sc a decode b origin startImage z)
    (right : Invocation x.file c book sc a' decode' b' origin' first' last')
    (ran : applyPlan x.file c sc book l a = some (p,m))
    (ran' : applyPlan x.file c sc book l' a' = some (p',m')) :
    ∃ u v u' v', backBytes x.file a.request.order origin z = some (u,v) ∧
      backBytes x.file a'.request.order origin' last' = some (u',v') ∧
      ∀ k < a.request.order.size,
        decode (copied a.request.order (lift v) k) =
        decode' (copied a'.request.order (lift v') k) := by
  obtain ⟨_,u,v,h,_,one⟩ := committed ok precision left ran
  obtain ⟨_,u',v',h',_,two⟩ := committed ok precision right ran'
  refine ⟨u,v,u',v',h,h',fun k lt => ?_⟩
  rw [one k lt,same]
  exact (two k (same ▸ lt)).symm


end SoraSwap.CodeC10N3xHandoff

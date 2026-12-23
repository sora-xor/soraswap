/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericPrivate
import SoraSwap.CodeC10InputTree

/-! Replay private commands with field-wise numeric decoding. The
equality includes rejection, every byte of each event, remaining gas,
the heap cursor and the whole private guest state. -/
namespace SoraSwap.CodeC10InputStages
open CodeC10Image (File)
open CodeC10ScrubState (Image)
open CodeC10InputTransport (Packet)
open CodeC10InputSelector (index nominal admissible clear Access)
open CodeC10InputHost (Grant allocate cost)
open CodeC10TagWords (Record translate)
open CodeC10TagMachine (Event step)
open CodeC10InputSteps (Command State Output Op fee)
open CodeC10InputReplay (Capture Source initial eligible)
open CodeC10InputTree (Job Call Batch)
open CodeC10TagBoundary (Past idle)

def fetch (rs : Packet) (s : Image) (u : Nat) :=
  (NumericPrivate.select rs (index s) (nominal s)).bind (allocate u s.layout.heap)

def reserve (rs : Packet) (s : Image) (u gas : Nat) (frame : Access) : Nat × Option Grant :=
  if admissible s frame && decide (cost ≤ gas) then (gas-cost,fetch rs s u) else (gas,none)

def issue (rs : Packet) (s : Image) (u gas : Nat) :=
  if clear s && decide (cost ≤ gas) then fetch rs s u else none

def plan (rs : Packet) (s : State) (gas : Nat) : Op → Option (Record × Nat)
  | .data w k => some (.data w k,s.cursor)
  | .publish w k => some (.hostWrite w k,s.cursor)
  | .input w k => (issue rs s.stage.vm s.cursor gas).map fun g => (.input w g.write k,g.cursor)

def advance (f : File) (rs : Packet) (s : State) (c : Command) : Option (Event × State) := do
  if c.charge > s.gas then none else
    let fuel := s.gas - c.charge
    let (r,u) ← plan rs s fuel c.op
    let e ← translate f r
    let p ← step s.stage e
    return (e,⟨p,u,fuel - fee c.op⟩)

def run (f : File) (rs : Packet) (s : State) : List Command → Option Output
  | [] => some ⟨s,[]⟩
  | c::cs => do
    let (e,t) ← advance f rs s c
    let o ← run f rs t cs
    return ⟨o.final,e::o.events⟩

def execute (a : Capture) :=
  if eligible a then run a.file a.raw (initial a) a.path else none

def prepare : Source → Option Past
  | .ordinary vm => if !vm.zk && idle vm then some ⟨vm,[]⟩ else none
  | .privateRun a => (execute a).map fun o => ⟨a.snapshot,o.events⟩

def request (j : Job) : Option CodeC10TagTree.Job := do
  let past ← prepare j.source
  return ⟨past,j.program,j.finish⟩

def branches : List Call → Option (List CodeC10TagTree.Call)
  | [] => some []
  | .child name job sub::rest => do
    let r ← request job
    let xs ← branches sub
    let ys ← branches rest
    return .child name r xs::ys

def build (a : Batch) : Option CodeC10TagTree.Batch := do
  let j ← request a.root
  let xs ← branches a.calls
  return ⟨j,xs⟩

theorem fetched : fetch = CodeC10InputHost.fetch := by
  funext rs s u
  rw [fetch,CodeC10InputHost.fetch,NumericPrivate.selected]

theorem charged : reserve = CodeC10InputHost.reserve := by
  funext rs s u gas frame
  rw [reserve,CodeC10InputHost.reserve,fetched]

theorem issued : issue = CodeC10InputHost.issue := by
  funext rs s u gas
  rw [issue,CodeC10InputHost.issue,fetched]

theorem planned : plan = CodeC10InputSteps.plan := by
  funext rs s gas op
  cases op <;> simp only [plan,issued,CodeC10InputSteps.plan]

theorem advanced : advance = CodeC10InputSteps.advance := by
  funext f rs s c
  rw [advance,CodeC10InputSteps.advance,planned]

theorem executed : run = CodeC10InputSteps.run := by
  funext f rs s cs
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [run,CodeC10InputSteps.run,advanced,ih]

theorem prepared : prepare = CodeC10InputReplay.prepare := by
  funext z
  cases z with
  | ordinary => rfl
  | privateRun a =>
    simp only [prepare,CodeC10InputReplay.prepare,execute,CodeC10InputReplay.execute,executed]

theorem requested : request = CodeC10InputTree.request := by
  funext j
  rw [request,CodeC10InputTree.request,prepared]

theorem nested (xs : List Call) : branches xs = CodeC10InputTree.branches xs := by
  induction xs using branches.induct with
  | case1 => rw [branches,CodeC10InputTree.branches]
  | case2 name job sub rest inner tail =>
    rw [branches,CodeC10InputTree.branches,requested,inner,tail]

theorem same : build = CodeC10InputTree.build := by
  funext a
  rw [build,CodeC10InputTree.build,requested,nested]

theorem verified {a : Batch} {b : CodeC10TagTree.Batch} :
    build a = some b ↔ CodeC10InputTree.Verified a b := by
  rw [same,CodeC10InputTree.verified]

theorem aligned {a b : Batch} (eq : CodeC10InputTree.Same a b) :
    Option.Rel CodeC10TagTree.Aligned (build a) (build b) := by
  rw [same]
  exact CodeC10InputTree.aligned eq

end SoraSwap.CodeC10InputStages

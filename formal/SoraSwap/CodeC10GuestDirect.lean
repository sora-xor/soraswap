/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestJournal

/-! A second direction of the queue proof. Start with the actual register
windows and readers, without an assumed source journal. Every decoded
global request must account for exactly one queued instruction, in order,
with the corresponding effective origin, registration home and gas quote. -/
namespace SoraSwap.CodeC10GuestDirect
open CodeC10GuestQueue (Window Settings reads send replay Aligned)
open CodeC10GuestJournal (windows)
open CodeC10GuestTree (Principal Closed)
open CodeC10HostQueue (State Pricing Effect Instruction build enqueue issued change stamp project)
open CodeC10HostFrame (Request decode)
open CodeC10Queue (Valid Catalog)
open CodePolicy (number)
open AssetTrace (kind)

variable {n : Nat} {query : Option Catalog} {fees : Pricing n}
  {s t : State n} {w : Window} {d : Settings n} {r : Request n}
  {ws : List Window} {ds : List (Settings n)} {rs : List (Request n)} {gs : List Nat}

def global (rs : List (Request n)) := rs.all fun req => req.dataspace.isNone

def effect (d : Settings n) (r : Request n) : Effect n :=
  ⟨stamp d.origin,issued r.op (r.home.getD "")⟩

def emitted (ds : List (Settings n)) (rs : List (Request n)) :=
  ds.zipWith effect rs

theorem decoded (h : decode d.decoder w.id w.regs = some r) :
    w.id = number (kind r.op.action) := by
  simp only [decode,bind,Option.bind_eq_some_iff,pure] at h
  obtain ⟨_,_,h⟩ := h
  split at h <;> try contradiction
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    repeat' obtain ⟨_,_,h⟩ := h
    assumption

theorem operations (h : reads ws ds = some rs) :
    ws.map Window.id = rs.map (fun r => number (kind r.op.action)) ∧
    rs.length = ds.length ∧ rs.length = ws.length := by
  induction ws generalizing ds rs with
  | nil =>
    cases ds with
    | nil => cases Option.some.inj h; exact ⟨rfl,rfl,rfl⟩
    | cons => contradiction
  | cons w tail ih =>
    cases ds with
    | nil => contradiction
    | cons d rest =>
      simp only [reads,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨req,head,more,hist,rfl⟩ := h
      obtain ⟨eq,params,len⟩ := ih hist
      simp only [List.map_cons,decoded head,eq,List.length_cons,params]
      exact ⟨trivial,trivial,by omega⟩

theorem built {v : Instruction n} (valid : Valid change s.queued)
    (scope : r.dataspace = none) (h : build query s.queued r = some v) :
    v = issued r.op (r.home.getD "") := by
  rcases r with ⟨⟨a,action⟩,home,space⟩
  change space = none at scope
  subst space
  cases action with
  | registerOnce => cases home <;> simp_all [build,issued]
  | mint | burn => exact (Option.some.inj h).symm
  | transfer =>
    simp only [build,Option.map_eq_some_iff] at h
    obtain ⟨z,ok,rfl⟩ := h
    cases (CodeC10Queue.globalOnly valid).mp ok |>.1
    rfl

theorem exactQueue (valid : Valid change s.queued)
    (seen : reads ws ds = some rs) (scope : global rs)
    (ran : replay query fees s ws ds = some (t,gs)) :
    Valid change t.queued ∧ t.queued.items = s.queued.items ++ emitted ds rs ∧
    (emitted ds rs).mapM (fun e => project e.instruction) = some (rs.map Request.op) ∧
    (emitted ds rs).mapM (fun e => fees.gas e.instruction) = some gs ∧
    (emitted ds rs).map Effect.origin = ds.map (fun d => stamp d.origin) := by
  induction ws generalizing ds rs gs s with
  | nil =>
    cases ds with
    | nil =>
      cases Option.some.inj seen
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
      exact ⟨valid,by simp [emitted],rfl,rfl,rfl⟩
    | cons => contradiction
  | cons w tail ih =>
    cases ds with
    | nil => contradiction
    | cons d rest =>
      simp only [reads,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
      obtain ⟨req,hit,more,readTail,rfl⟩ := seen
      simp only [global,List.all_cons,Bool.and_eq_true,Option.isNone_iff_eq_none] at scope
      simp only [replay,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,
        Prod.mk.injEq] at ran
      obtain ⟨u,g,accepted,_,gs,runTail,rfl,rfl⟩ := ran
      simp only [send,bind,hit,Option.bind_some,Option.bind_eq_some_iff] at accepted
      obtain ⟨instr,constructed,put⟩ := accepted
      cases built valid scope.1 constructed
      have quote := (CodeC10HostQueue.retained.mp put).1
      obtain ⟨next,added,_⟩ := CodeC10HostQueue.appended put valid
      obtain ⟨last,items,ops,gas,stamps⟩ := ih next readTail scope.2 runTail
      have extend : emitted (d::rest) (req::more) = effect d req :: emitted rest more := rfl
      simp only [extend,last,items,added,List.append_assoc,List.cons_append,List.nil_append,
        List.mapM_cons,List.map_cons,effect,CodeC10HostQueue.issue,ops,quote,gas,stamps]
      exact ⟨trivial,trivial,rfl,rfl,trivial⟩

theorem globalRequests (xs : List (CodeC10HostQueue.Input n)) (ops : List (Ledger.Op n)) :
    global (CodeC10GuestQueue.requests xs ops) := by
  induction xs generalizing ops with
  | nil => rfl
  | cons i xs ih =>
    cases ops with
    | nil => rfl
    | cons o ops =>
      change true && global (CodeC10GuestQueue.requests xs ops) = true
      rw [ih]; rfl

/-- The asset kind of every decoded instruction is fixed by its actual
service number, even without an assumed source journal. -/
theorem authorized {files bundle table j children} {ps : List Principal}
    (audit : CodeC10ByteAudit.Checked files bundle table)
    (tree : Closed files bundle table j children ps)
    (seen : reads (windows ps) ds = some rs)
    {i : Nat} {req : Request n} (hit : rs[i]? = some req) :
    CodeTrace.Permission bundle j.source (kind req.op.action) ∧
    ∃ p card, ps[i]? = some p ∧ p.site.visit.id = number (kind req.op.action) ∧
      CodeC10ByteAssets.Write files table p.site.image p.site.root p.site.visit.trail
        (kind req.op.action) card := by
  have ids := (operations seen).1
  have atIndex := congrArg (fun l => l[i]?) ids
  simp only [windows,List.getElem?_map,hit,Option.map_some] at atIndex
  cases loc : ps[i]? with
  | none => rw [loc] at atIndex; contradiction
  | some p =>
    rw [loc,Option.map_some,Option.map_some] at atIndex
    obtain ⟨op,card,h,allowed,write⟩ :=
      CodeC10GuestTree.authorized audit tree (List.mem_of_getElem? loc)
    have same : number op = number (kind req.op.action) := h.symm.trans (Option.some.inj atIndex)
    have eq : op = kind req.op.action := by
      revert same
      generalize kind req.op.action = value
      cases op <;> cases value <;> decide
    subst op
    exact ⟨allowed,p,card,rfl,h,write⟩

end SoraSwap.CodeC10GuestDirect

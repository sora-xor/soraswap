/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStoragePlan
import SoraSwap.BridgeIsolation

/-! Recover storage observations from the guest's own service boundaries.
These records are private and contain read ports. A successful trace
must follow the statically certified sequence, even across nested returns. -/
namespace SoraSwap.BridgeStorageTrace
open CodeC10Guest (Context State setup initial step current action run execute release)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (service Occurrence)
open CodeC10ByteTrace (Path state)
open CodeC10ControlStep (tick)
open CodeC10Image (Root text)
open CodeC10MemoryPort (ReadPort single)
open CodeC10BytePC (Word)
open BridgeStoragePlan (Site emit rest dead tracked suffix)
open BridgeControl (Safe)
open BridgeExecution (Image Supplied)
open BridgeGuest (audit)
open CodeC10GuestPrivacy (Same Fresh)

structure Window where
  site : Site
  first : Word
  second : Word
  result : Word
  input : ReadPort
  output : ReadPort

def window (c : Context) (s u : State) (id : Nat) : Window :=
  ⟨((state c.image.file s.trail).pc,id),current s 10,current s 11,
    u.regs 10,single s.space,single u.space⟩

def select (c : Context) (s u : State) :=
  ((service c s).toList.filter tracked).map (window c s u)

def scan (c : Context) : Nat → State → Option (List Window)
  | 0,_ => some []
  | n+1,s => do
    let u ← step c s
    let xs ← scan c n u
    return select c s u ++ xs

def capture (j : Invocation) := do
  let f ← setup j.ctx j.root j.regs
  scan j.ctx j.steps (initial j.ctx j.root j.regs j.mem f)

def history (c : Context) (xs : List Occurrence) :=
  (xs.filter fun v => tracked v.id).map fun v => ((state c.image.file v.trail).pc,v.id)

variable {c : Context} {r : Root} {bits n k : Nat} {j : Invocation}
  {s t u v : State} {pc : CodeFlow.State} {prior : List Nat}
  {xs : List Window} {vs : List Occurrence}

theorem selected (root : r ∈ c.image.directory)
    (path : Path c.image.file r s.trail pc prior) :
    (select c s u).map Window.site =
      emit pc.pc (CodeC10Control.instruction (text c.image.file) pc.pc) := by
  have host (id : Nat) : service c s = some id ↔
      CodeC10Control.instruction (text c.image.file) pc.pc = .host id := by
    rw [CodeC10GuestHistory.fetched,path.frame,
      CodeC10ControlStep.fetched c.image.proof
        ((c.image.proof.all _ root).execution _ (CodeC10TargetFlow.run path.history)).1]
    rw [CodeC10Control.instruction,CodeC10Control.syscalls,CodeImage.fetch_eq]
    rfl
  have currentPC := (CodeC10ByteTrace.unique c.image.proof root path).1
  cases eq : service c s with
  | none =>
    simp only [select,eq,Option.toList_none,List.filter_nil,List.map_nil]
    unfold emit
    split
    · rename_i id inst
      exact absurd ((host id).mpr inst) (by simp [eq])
    rfl
  | some id =>
    rw [(host id).mp eq]
    by_cases test : tracked id = true <;> simp [select,eq,window,currentPC,emit,test]

theorem complete (image : Image c.image.file bits)
    (plan : BridgeStoragePlan.check c.image.file bits = true) (root : r ∈ c.image.directory)
    (path : Path c.image.file r s.trail pc prior) (safe : Safe (text c.image.file) bits pc)
    (go : audit c n s = some t)
    (finish : tick c.image.file t.trail.frame (current t) = some .returned) :
    dead pc.pc = false ∧ ∃ windows, scan c n s = some windows ∧
      windows.map Window.site = rest pc := by
  induction n generalizing pc prior s with
  | zero =>
    cases Option.some.inj go
    obtain ⟨ret,outer⟩ := CodeC10ByteTrace.step c.image.proof root path finish
    obtain ⟨alive,nil⟩ := BridgeStoragePlan.returned plan safe.1 ret outer
    exact ⟨alive,[],rfl,nil.symm⟩
  | succ n ih =>
    rw [audit] at go
    split at go
    · rename_i seen
      obtain ⟨mid,hit,more⟩ := Option.bind_eq_some_iff.mp go
      have moved := CodeC10Guest.control hit
      obtain ⟨next,edge,path'⟩ := CodeC10ByteTrace.continues c.image.proof root path moved
      have live := of_decide_eq_true (Bool.and_eq_true_iff.mp safe.1).1
      have valid := BridgeControl.follow image.closed c.image.proof live path.frame path'.frame seen moved
      obtain ⟨alive,windows,scanned,order⟩ :=
        ih path' (BridgeControl.preserves image.closed safe edge valid) more
      obtain ⟨first,seq⟩ := BridgeStoragePlan.follow plan safe.1 edge valid alive
      refine ⟨first,select c s mid ++ windows,?_,?_⟩
      · simp [scan,hit,scanned]
      · rw [List.map_append,selected root path,order,seq]
    contradiction

theorem scheduled {out p bs} (image : Image j.image.file bits)
    (plan : BridgeStoragePlan.check j.image.file bits = true) (root : j.root ∈ j.image.directory)
    (entry : j.root.address / 4 = 1616) (args : Supplied j p 0 bs bs) (done : j.done = some out) :
    ∃ windows, capture j = some windows ∧ windows.map Window.site = suffix 1616 := by
  simp only [Invocation.done,CodeC10Guest.result,bind,Option.bind_eq_some_iff] at done
  obtain ⟨d,start,last,go,endOK⟩ := done
  have pass := BridgeExecution.enter image root entry args (Option.bind_eq_some_iff.mpr ⟨d,start,go⟩)
  rw [BridgeGuest.enter,start,Option.bind_some] at pass
  have finish : tick j.image.file last.trail.frame (current last) = some .returned := by
    rw [release] at endOK
    split at endOK <;> try contradiction
    split at endOK <;> try contradiction
    rename_i test
    have close := test.2
    rw [CodeC10FrameReturn.close] at close
    split at close <;> first | exact close | contradiction
  have safe : Safe (text j.image.file) bits ⟨j.root.address / 4,[]⟩ := by
    have closed := image.closed
    simp only [BridgeControl.check,Bool.and_eq_true] at closed
    exact ⟨entry.symm ▸ closed.1.1.1.2,by simp⟩
  obtain ⟨_,windows,scanned,order⟩ :=
    complete (s := initial j.ctx j.root j.regs j.mem d) image plan root (CodeC10ByteTrace.start j.image.proof root) safe pass finish
  exact ⟨windows,Option.bind_eq_some_iff.mpr ⟨d,start,scanned⟩,by simpa [rest,entry] using order⟩

theorem recorded (ok : scan c n s = some xs)
    (log : CodeC10GuestHistory.scan c n k s = some vs) :
    xs.map Window.site = history c vs := by
  induction n generalizing s xs vs k with
  | zero =>
    cases Option.some.inj ok
    cases Option.some.inj log
    rfl
  | succ n ih =>
    obtain ⟨mid,tail,hit,more,rfl⟩ := CodeC10GuestHistory.uncons log
    simp only [scan,hit,bind,pure,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨ys,scanned,rfl⟩ := ok
    rw [List.map_append,ih scanned more]
    cases h : service c s with
    | none => simp [select,h,CodeC10GuestHistory.prepend]
    | some id =>
      by_cases ok : tracked id = true <;>
        simp [select,h,window,CodeC10GuestHistory.prepend,CodeC10GuestHistory.entry,history,ok]

theorem history_eq (ok : capture j = some xs) (log : j.history = some vs) :
    xs.map Window.site = history j.ctx vs := by
  obtain ⟨d,ready,scanned⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Invocation.history,CodeC10GuestHistory.collect,ready,Option.bind_some] at log
  exact recorded scanned log

theorem sameSelection (before : Same s t) (after : Same u v) :
    select c s u = select c t v := by
  simp only [select,service,CodeC10GuestPrivacy.actions before]
  apply congrArg (fun f => List.map f _)
  funext id
  simp only [window,before.trail,
    CodeC10GuestPrivacy.bank before,after.regs,CodeC10MemoryPort.views before.space,
    CodeC10MemoryPort.views after.space]

theorem sameScan (agree : Same s t) : scan c n s = scan c n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan]
    cases left : step c s with
    | none =>
      cases right : step c t with
      | none => rfl
      | some q =>
        obtain ⟨_,clash,_⟩ := CodeC10GuestPrivacy.lockstep (CodeC10GuestPrivacy.symm agree) q right
        rw [left] at clash
        contradiction
    | some q =>
      obtain ⟨v,other,equal⟩ := CodeC10GuestPrivacy.lockstep agree q left
      simp only [other,bind,Option.bind_some,ih equal,sameSelection agree equal]

theorem hidden {f m} (start : setup j.ctx j.root j.regs = some f) (change : Fresh f j.mem m) :
    capture j = capture {j with mem := m} := by
  simp only [capture,start,bind,Option.bind_some]
  exact sameScan (CodeC10GuestPrivacy.start change)

end SoraSwap.BridgeStorageTrace

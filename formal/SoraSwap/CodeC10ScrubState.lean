/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubRegisters
import SoraSwap.CodeC10ScrubRecorder

/-! Fail-closed model of the exclusive owner's private cleanup, through
the point where tags retire. The external diagnostic recorder is separate
from the VM's trace and attached read/write logs. -/
namespace SoraSwap.CodeC10ScrubState
open CodeC10Region (Region Memory)
open CodeC10ScrubRanges (Canonical Covered)
open CodeC10ScrubWalk (fits validate erase)
open CodeC10ScrubRegisters (File hasPrivate scrub)
open CodeC10ScrubRecorder (Log record Ready)
open CodeC10OwnerMap (Map Valid)
open CodeC10Bitmap (Byte)

structure Logs where
  trace : List Byte
  reads : List Byte
  writes : List Byte
  deriving DecidableEq, Repr

structure Image where
  layout : Map
  size : Nat
  mem : Memory
  labels : List Region
  regs : File
  zk : Bool
  logs : Logs
  recorder : Option Log

def ordered : List Region → Bool
  | [] => true
  | r::xs => decide (r.start < r.stop) &&
    xs.all (fun s => decide (r.stop < s.start)) && ordered xs

/-- Reject inconsistent imports before using the native traversal. -/
def ValidImage (s : Image) :=
  Valid s.layout ∧ s.size < 2^64 ∧ s.layout.top ≤ s.size ∧
    CodeC10ScrubRegisters.valid s.regs ∧ Canonical s.labels

def accept (s : Image) :=
  decide (Valid s.layout ∧ s.size < 2^64 ∧ s.layout.top ≤ s.size ∧
    CodeC10ScrubRegisters.valid s.regs) && ordered s.labels

def had (s : Image) := s.zk || hasPrivate s.regs || !s.labels.isEmpty

def after (s : Image) (log : Option Log) : Image :=
  {s with mem := erase s.mem s.labels, labels := [], regs := scrub s.regs,
          logs := if had s then ⟨[],[],[]⟩ else s.logs, recorder := log}

def capture (s : Image) : Option (Option Log) :=
  if s.labels.isEmpty then some s.recorder else
  match s.recorder with
  | none => some none
  | some d => (record d s.size s.labels s.mem).map some

def clean (s : Image) : Option Image := do
  guard (accept s && validate s.layout s.size s.labels)
  let log ← capture s
  return after s log

def attempt (s : Image) : Bool × Image :=
  match clean s with
  | none => (false,s)
  | some t => (true,t)

def Admitted (s : Image) :=
  ValidImage s ∧ (∀ r ∈ s.labels, fits s.layout s.size r) ∧
    (s.labels ≠ [] → ∀ d, s.recorder = some d → Ready d s.size s.labels)

variable {s t u : Image} {xs : List Region} {i : Nat} {log : Option Log}

theorem canonical : ordered xs ↔ Canonical xs := by
  induction xs with
  | nil => simp [Canonical,ordered]
  | cons a xs ih =>
    simp [ordered,List.all_eq_true,CodeC10ScrubRanges.cons,ih,and_assoc]

theorem accepted : accept s ↔ ValidImage s := by
  simp [accept,ValidImage,canonical,and_assoc]

theorem captured (ok : ValidImage s) :
    (∃ log, capture s = some log) ↔
    (s.labels ≠ [] → ∀ d, s.recorder = some d → Ready d s.size s.labels) := by
  by_cases empty : s.labels = []
  · simp [capture,empty]
  have live : s.labels.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
  cases eq : s.recorder with
  | none => simp [capture,live,eq]
  | some d =>
    simp only [capture,live,eq,Bool.false_eq_true,ite_false,Option.map_eq_some_iff,
      CodeC10ScrubRecorder.recorded ok.2.2.2.2]
    constructor
    · rintro ⟨_,_,⟨ready,_⟩,_⟩ _ _ eq
      cases Option.some.inj eq
      exact ready
    · exact fun h => ⟨_,_,⟨h empty d rfl,rfl⟩,rfl⟩

theorem cleaned :
    clean s = some t ↔ ValidImage s ∧ (∀ r ∈ s.labels, fits s.layout s.size r) ∧
      ∃ log, capture s = some log ∧ t = after s log := by
  simp only [clean,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  constructor
  · rintro ⟨_,go,d,captured,rfl⟩
    simp [guard,accepted] at go
    exact ⟨go.1,(CodeC10ScrubWalk.validated go.1.2.2.2.2).mp go.2,d,captured,rfl⟩
  · rintro ⟨ok,fits',d,seen,rfl⟩
    have check := (CodeC10ScrubWalk.validated ok.2.2.2.2).mpr fits'
    exact ⟨(),by simp [guard,accepted.mpr ok,check],d,seen,rfl⟩

theorem admitted : (∃ t, clean s = some t) ↔ Admitted s := by
  constructor
  · rintro ⟨_,go⟩
    obtain ⟨ok,all,log,seen,_⟩ := cleaned.mp go
    exact ⟨ok,all,(captured ok).mp ⟨log,seen⟩⟩
  · rintro ⟨ok,all,ready⟩
    obtain ⟨log,seen⟩ := (captured ok).mpr ready
    exact ⟨_,cleaned.mpr ⟨ok,all,log,seen,rfl⟩⟩

theorem atomic : attempt s = (false,s) ↔ ¬Admitted s := by
  rw [← admitted,attempt]
  cases clean s <;> simp

structure Done (s t : Image) : Prop where
  erased : ∀ i, Covered s.labels i → t.mem i = 0
  publicByte : ∀ i, ¬Covered s.labels i → t.mem i = s.mem i
  registers : ∀ j, CodeC10ScrubRegisters.secret s.regs j → t.regs.words j = 0
  publicWord : ∀ j, ¬CodeC10ScrubRegisters.secret s.regs j → t.regs.words j = s.regs.words j
  retired : t.labels = [] ∧ hasPrivate t.regs = false
  cleared : had s → t.logs = ⟨[],[],[]⟩
  kept : had s = false → t.logs = s.logs
  shape : t.layout = s.layout ∧ t.size = s.size ∧ t.zk = s.zk
  diagnostics : capture s = some t.recorder

theorem done (go : clean s = some t) : Done s t := by
  obtain ⟨ok,_,log,seen,rfl⟩ := cleaned.mp go
  have h := ok.2.2.2.2
  exact ⟨fun _ => CodeC10ScrubWalk.erased h,fun _ => CodeC10ScrubWalk.kept h,
    fun _ => CodeC10ScrubRegisters.erased,fun _ => CodeC10ScrubRegisters.kept,
    ⟨rfl,CodeC10ScrubRegisters.noneLeft ok.2.2.2.1⟩,
    fun yes => by simp [after,yes],fun no => by simp [after,no],⟨rfl,rfl,rfl⟩,seen⟩

theorem unchanged (go : clean s = some t) (i : Nat)
    (away : i < 0x100000 ∨ (0x200000 ≤ i ∧ i < 0x300000) ∨ s.layout.top ≤ i) :
    t.mem i = s.mem i := by
  obtain ⟨ok,all,_⟩ := cleaned.mp go
  apply (done go).publicByte
  intro hit
  have h := ok.2.2.2.2
  have loc := CodeC10ScrubWalk.location h ((CodeC10ScrubWalk.validated h).mpr all) hit
  have cap := ok.1.heap
  have base := ok.1.floor
  omega

theorem repeatClean (go : clean s = some t) : clean t = some t := by
  obtain ⟨ok,all,log,capture',rfl⟩ := cleaned.mp go
  have f : CodeC10ScrubRegisters.valid (scrub s.regs) := by
    have away : ¬CodeC10ScrubRegisters.secret s.regs 0 := by simp [CodeC10ScrubRegisters.secret]
    exact ⟨(CodeC10ScrubRegisters.kept away).trans ok.2.2.2.1.1,
      CodeC10ScrubRegisters.empty ok.2.2.2.1 (by decide)⟩
  have again : scrub (scrub s.regs) = scrub s.regs := by
    suffices stable : ∀ k, k < 32 → CodeC10ScrubRegisters.through (scrub s.regs) k = scrub s.regs from
      stable 31 (by decide)
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro lt
      rw [CodeC10ScrubRegisters.through,ih (by omega),CodeC10ScrubRegisters.clear,
        CodeC10ScrubRegisters.empty ok.2.2.2.1 lt]
      rfl
  have valid : ValidImage (after s log) :=
    ⟨ok.1,ok.2.1,ok.2.2.1,f,by simp [after,Canonical]⟩
  refine cleaned.mpr ⟨valid,by simp [after],log,rfl,?_⟩
  have empty := CodeC10ScrubRegisters.noneLeft ok.2.2.2.1
  by_cases zk : s.zk = true <;> simp [after,had,empty,zk,again,erase,CodeC10ScrubWalk.visit,CodeC10ScrubWalk.walk]

end SoraSwap.CodeC10ScrubState

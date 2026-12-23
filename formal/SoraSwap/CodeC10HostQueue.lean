/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostFrame
import SoraSwap.CodeC10Retention

/-!
From a public register frame to a retained instruction in the production
host model. Context and grant identifiers are opaque. The authority of
an effect is the active contract subject whenever a frame is installed.
The account named by an instruction is a separate field.
-/
namespace SoraSwap.CodeC10HostQueue
open CodeC10Queue (Policy Scope Queue Catalog Valid lookup push transfer)
open CodeC10HostFrame (Request Word Decoder read expected)
open CodeC10Retention (Status Counts attempt)
open CodeC10Events (Event service)
open Ledger (Asset)

structure Frame where
  subject : Nat
  context : Nat
  deriving DecidableEq

structure Origin where
  sender : Nat
  active : Option Frame
  grant : Option Nat
  deriving DecidableEq

structure Stamp where
  authority : Nat
  active : Option Frame
  grant : Option Nat
  deriving DecidableEq

def stamp (origin : Origin) : Stamp :=
  ⟨(origin.active.map Frame.subject).getD origin.sender,origin.active,origin.grant⟩

/-- Only the profile accepted by the C10 decoder is constructed here.
The external cases represent preexisting entries and staged effects. -/
inductive Instruction (n : Nat) where
  | register (asset : Asset) (home : String)
  | mint (asset : Asset) (dst : Fin n) (amount : Nat)
  | burn (asset : Asset) (src : Fin n) (amount : Nat)
  | move (asset : Asset) (src dst : Fin n) (amount : Nat) (scope : Scope)
  | define (asset : Asset) (policy : Policy)
  | remove (asset : Asset)
  | other (key : Nat)

structure Effect (n : Nat) where
  origin : Stamp
  instruction : Instruction n

variable {n : Nat}

/-- Erasing the scope is sound only on the global principal subset. -/
def project : Instruction n → Option (Ledger.Op n)
  | .register a _ => some ⟨a,.registerOnce⟩
  | .mint a i q => some ⟨a,.mint i q⟩
  | .burn a i q => some ⟨a,.burn i q⟩
  | .move a i j q .global => some ⟨a,.transfer i j q⟩
  | _ => none

def change (e : Effect n) : Option (Asset × Option Policy) :=
  match e.instruction with
  | .register a _ => some (a,some .global)
  | .define a policy => some (a,some policy)
  | .remove a => some (a,none)
  | _ => none

structure State (n : Nat) where
  queued : Queue (Effect n)
  meter : Status

def build (query : Option Catalog) (q : Queue (Effect n)) (r : Request n) :
    Option (Instruction n) :=
  match r.op.action with
  | .registerOnce => r.home.map fun home => .register r.op.asset home
  | .mint i k => some (.mint r.op.asset i k)
  | .burn i k => some (.burn r.op.asset i k)
  | .transfer i j k => (transfer change query q r.op.asset r.dataspace).map
      fun scope => .move r.op.asset i j k scope

structure Input (n : Nat) where
  event : Event Word String
  decoder : Decoder n
  origin : Origin

structure Pricing (n : Nat) where
  gas : Instruction n → Option Nat
  size : Instruction n → Option Nat
  limit : Counts

def record (s : State n) (origin : Origin) (instr : Instruction n) (meter : Status) : State n :=
  ⟨push change s.queued ⟨stamp origin,instr⟩,meter⟩

/-- A missing quote or refusal prevents successful syscall completion.
The sticky output check is included before returning success. -/
def enqueue (fees : Pricing n) (s : State n) (origin : Origin) (instr : Instruction n) :
    Option (State n × Nat) := do
  let gas ← fees.gas instr
  let meter := attempt fees.limit s.meter (fees.size instr)
  guard (!meter.refused)
  return (record s origin instr meter,gas)

def submit (query : Option Catalog) (fees : Pricing n) (s : State n) (i : Input n) := do
  let request ← read i.decoder i.event
  let instr ← build query s.queued request
  enqueue fees s i.origin instr

def world (query : Option Catalog) (q : Queue (Effect n)) : Option Catalog :=
  query.map fun base => CodeC10Queue.replay change base q.items

def allowed (state : Option Catalog) (o : Ledger.Op n) : Bool :=
  match o.action with
  | .transfer .. => (state.bind fun cat => cat o.asset) == some .global
  | _ => true

def issued (o : Ledger.Op n) (home : String) : Instruction n :=
  match o.action with
  | .registerOnce => .register o.asset home
  | .mint i k => .mint o.asset i k
  | .burn i k => .burn o.asset i k
  | .transfer i j k => .move o.asset i j k .global

def home (e : Event Word String) := (CodeC10Exposure.domain (service e)).getD ""

variable {q : Queue (Effect n)} {query : Option Catalog} {o : Ledger.Op n}
  {e : Event Word String} {r : CodePublicFrame.Reader n} {s t : State n}
  {fees : Pricing n} {gas : Nat} {origin : Origin} {instr : Instruction n}

theorem issue (o : Ledger.Op n) (domain : String) :
    project (issued o domain) = some o := by
  rcases o with ⟨_,action⟩
  cases action <;> rfl

theorem policy (valid : Valid change q) (id : Asset) :
    transfer change query q id none =
      if ((world query q).bind fun cat => cat id) == some .global then some .global else none := by
  cases query with
  | none => rfl
  | some base =>
    simp only [transfer,world,Option.bind_eq_bind,Option.map_some,Option.bind_some,
      CodeC10Queue.resolves valid]
    have aux (x : Option Policy) :
        (x.bind fun p => CodeC10Queue.scope p none) =
          if x == some .global then some .global else none := by
      cases x with
      | none => rfl
      | some p => cases p <;> rfl
    exact aux _

theorem domain (recovered : CodePublicFrame.recover r (service e) = some o)
    (reg : o.action = .registerOnce) : CodeC10Exposure.domain (service e) = some (home e) := by
  generalize he : service e = p at recovered ⊢
  unfold home
  rw [he]
  unfold CodePublicFrame.recover at recovered
  split at recovered <;> simp [Option.bind_eq_some_iff] at recovered
  all_goals
    repeat' first
      | obtain ⟨_,_,recovered⟩ := recovered
      | subst o
      | contradiction
      | rfl

theorem constructed (valid : Valid change q)
    (recovered : CodePublicFrame.recover r (service e) = some o) :
    build query q (expected (service e) o) =
      if allowed (world query q) o then some (issued o (home e)) else none := by
  have dom := domain recovered
  rcases o with ⟨asset,act⟩
  cases act with
  | registerOnce => simp [build,expected,allowed,issued,dom rfl]
  | transfer =>
    simp only [build,expected,allowed,issued,policy valid]
    split <;> rename_i h
    · exact (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  | mint | burn => rfl

theorem retained :
    enqueue fees s origin instr = some (t,gas) ↔
      fees.gas instr = some gas ∧
      (attempt fees.limit s.meter (fees.size instr)).refused = false ∧
      t = record s origin instr (attempt fees.limit s.meter (fees.size instr)) := by
  simp [enqueue,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,ok,clean,eq,rfl⟩; exact ⟨ok,clean,eq.symm⟩
  · rintro ⟨ok,clean,rfl⟩; exact ⟨_,ok,clean,rfl,rfl⟩

theorem appended (accepted : enqueue fees s origin instr = some (t,gas))
    (valid : Valid change s.queued) :
    Valid change t.queued ∧ t.queued.items = s.queued.items ++ [⟨stamp origin,instr⟩] ∧
    t.meter.refused = false ∧ s.meter.refused = false := by
  obtain ⟨_,clean,rfl⟩ := retained.mp accepted
  exact ⟨CodeC10Queue.pushed valid _,rfl,clean,(CodeC10Retention.clean.mp clean).1⟩

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {i : Input n}

theorem execution (ok : CodeC10Coverage.Verified files bundle table)
    (valid : CodeC10Events.Valid files i.event)
    (ready : CodeC10HostFrame.Ready i.decoder r i.event)
    (recovered : CodePublicFrame.recover r (service i.event) = some o)
    (queue : Valid change s.queued) :
    submit query fees s i =
      if allowed (world query s.queued) o then
        enqueue fees s i.origin (issued o (home i.event))
      else none := by
  simp only [submit,CodeC10HostFrame.request ok valid ready recovered,Option.bind_eq_bind,
    Option.bind_some,constructed queue recovered]
  split <;> rfl

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (valid : CodeC10Events.Valid files i.event)
    (ready : CodeC10HostFrame.Ready i.decoder r i.event)
    (recovered : CodePublicFrame.recover r (service i.event) = some o)
    (queue : Valid change s.queued) :
    let ins := issued o (home i.event)
    let next := attempt fees.limit s.meter (fees.size ins)
    submit query fees s i = some (t,gas) ↔
      allowed (world query s.queued) o = true ∧ fees.gas ins = some gas ∧
      next.refused = false ∧ t = record s i.origin ins next := by
  rw [execution ok valid ready recovered queue]
  cases h : allowed (world query s.queued) o <;> simp [retained]

theorem contract (ok : CodeC10Coverage.Verified files bundle table)
    (valid : CodeC10Events.Valid files i.event)
    (ready : CodeC10HostFrame.Ready i.decoder r i.event)
    (recovered : CodePublicFrame.recover r (service i.event) = some o)
    (queue : Valid change s.queued) {active : Frame} (bound : i.origin.active = some active)
    (sent : submit query fees s i = some (t,gas)) :
    ∃ effect, t.queued.items = s.queued.items ++ [effect] ∧
      effect.origin = ⟨active.subject,some active,i.origin.grant⟩ ∧
      project effect.instruction = some o ∧ t.meter.refused = false ∧ Valid change t.queued := by
  obtain ⟨_,_,clean,rfl⟩ := (accepted ok valid ready recovered queue).mp sent
  exact ⟨_,rfl,by simp [stamp,bound],issue _ _,clean,CodeC10Queue.pushed queue _⟩

end SoraSwap.CodeC10HostQueue

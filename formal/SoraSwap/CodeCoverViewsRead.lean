/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverViews
import SoraSwap.CoverScan

/-!
Resolve symbolic return cells under accurate reads of an initialized
manager, its live table and the settlement balance. Negative identifiers
select no policy. The amount and price unit is 10⁻²⁸. Host arithmetic
is assumed representable. The caller observes typed returns and errors,
not the storage service's responses, gas or timing.
-/
namespace SoraSwap.CodeCoverViews
open CodeCoverMachine (Cell)
open CodePolicy (Loaded)
open CoverExecution (Config Controls State Ticket)
open CoverExecution.Projection (lookup nextId)

structure Settings where
  required : Nat
  job : Nat
  cadence : Nat
  enabled : Bool
  period : Nat
  limit : Nat
  next : Nat
  cursor : Nat
  last : Nat
  processed : Nat

structure World (n : Nat) where
  cfg : Config n
  ctl : Controls n
  state : State n
  table : CoverScan.Table
  settings : Settings

inductive Query where
  | main | automation | count | config | nextId | terms | lifecycle | reserve
  | state (id : Int)
  | observation (id : Int)
  | schedule (id : Int)
  | window (id : Int)
  deriving DecidableEq, Repr

def Query.key : Query → Option Int
  | .state i | .schedule i | .observation i | .window i => some i
  | _ => none

inductive Value (n : Nat) where
  | integer (v : Int)
  | quantity (v : Nat)
  | decimal (v : Int)
  | asset (a : Ledger.Asset)
  | account (who : Fin n)
  deriving DecidableEq, Repr

inductive Reply (n : Nat) where
  | returned (values : List (Value n))
  | aborted (table code : Nat)
  deriving DecidableEq, Repr

variable {n : Nat} {x y : Loaded}

def balance (w : World n) := CoverExecution.Projection.cash w.cfg w.state

def select (w : World n) : Query → Branch
  | .main => .main
  | .automation => .automation
  | .count => .count
  | .config => .config
  | .nextId => .nextId
  | .terms => .terms
  | .lifecycle => .lifecycle
  | .reserve => .reserve (decide (balance w > w.state.reserved))
  | .state i => .state (lookup w.state i.toNat).isSome
  | .observation i => .observation (lookup w.state i.toNat).isSome
  | .schedule i => .schedule (lookup w.state i.toNat).isSome
  | .window i => .window ((lookup w.state i.toNat).map fun t => t.ready == 0)

def field (w : World n) : Nat → Option (Value n)
  | 0 => some (.account w.cfg.owner)
  | 6 => some (.integer 1)
  | 7 => some (.integer w.settings.job)
  | 8 => some (.integer w.settings.cadence)
  | 9 => some (.integer w.ctl.cap)
  | 10 => some (.integer w.ctl.backlog)
  | 11 => some (.integer w.ctl.safeMode.toNat)
  | 12 => some (.integer w.ctl.withdrawalOnly.toNat)
  | 16 => some (.quantity w.state.reserved)
  | 18 => some (.integer w.state.live)
  | 25 => some (.account w.ctl.oracle)
  | 27 => some (.account w.cfg.vault)
  | 28 => some (.integer w.ctl.stale)
  | 30 => some (.integer w.ctl.rate)
  | 31 => some (.integer w.ctl.minTerm)
  | 32 => some (.integer w.ctl.maxTerm)
  | 33 => some (.integer w.ctl.minDuration)
  | 34 => some (.integer w.ctl.minCount)
  | 35 => some (.quantity w.ctl.minPayout)
  | 36 => some (.integer w.ctl.width)
  | 37 => some (.integer w.ctl.configured.toNat)
  | 41 => some (.integer w.settings.period)
  | 42 => some (.integer w.settings.limit)
  | 43 => some (.integer w.settings.enabled.toNat)
  | 44 => some (.integer w.settings.next)
  | 46 => some (.asset w.cfg.asset)
  | 51 => some (.integer w.settings.required)
  | 52 => some (.quantity w.state.premiums)
  | 53 => some (.quantity w.state.settled)
  | 55 => some (.integer w.settings.cursor)
  | 56 => some (.integer w.settings.last)
  | 57 => some (.integer w.settings.processed)
  | 58 => some (.integer (nextId w.state))
  | _ => none

def policyField (x : Ticket n) (slot : Nat) : Nat → Option (Value n)
  | 5 => some (.account x.owner)
  | 14 => some (.quantity x.terms.payout)
  | 17 => some (.integer slot)
  | 22 => some (.integer x.status)
  | 70 => some (.quantity x.paid)
  | 72 => some (.integer x.ready)
  | 74 => some (.integer x.opened)
  | 75 => some (.integer x.terms.term)
  | 76 => some (.integer x.track.count)
  | 77 => some (.integer x.track.last)
  | 78 => some (.decimal x.track.price)
  | 80 => some (.integer x.track.attestation)
  | 81 => some (.integer x.track.start)
  | 85 => some (.integer x.terms.duration)
  | 86 => some (.integer x.track.armed.toNat)
  | 90 => some (.decimal x.terms.lower)
  | 91 => some (.decimal x.terms.upper)
  | 92 => some (.integer x.terms.required)
  | 93 => some (.quantity x.terms.notional)
  | 94 => some (.quantity x.terms.premium)
  | 95 => some (.integer x.track.elapsed)
  | _ => none

def resolve (w : World n) (id : Nat) (p : Option (Ticket n)) : Cell → Option (Value n)
  | .lit 19 => some (.integer 1)
  | .lit 21 => some (.integer 0)
  | .lit 23 => some (.quantity 0)
  | .lit 83 => some (.decimal 0)
  | .field (.lit i) => field w i
  | .field (.key i (.encoded 4 .id)) => p.bind fun x => policyField x (w.table.index id) i
  | .cash (.field (.lit 27)) (.field (.lit 46)) => some (.quantity (balance w))
  | .binary 0x10144 (.cash (.field (.lit 27)) (.field (.lit 46))) (.field (.lit 16)) =>
    some (.quantity (balance w - w.state.reserved))
  | .binary 0x10105 (.field (.key 72 (.encoded 4 .id))) (.lit 73) =>
    p.map fun x => .integer (x.ready + 7200 : Nat)
  | _ => none

def read (file : CodeImage.File) (w : World n) (q : Query) : Option (Reply n) := do
  let r ← run (CodeCoverBlocks.load file) (select w q)
  match r.final with
  | .aborted t code => return .aborted t code
  | .returned cells =>
    let id := (q.key.getD 0).toNat
    return .returned (← cells.mapM (resolve w id (lookup w.state id)))

def answer (w : World n) : Query → Reply n
  | .main => .returned [.integer 1]
  | .automation => .returned [.integer 1,.integer w.settings.job,.integer w.settings.cadence,
      .integer w.ctl.cap,.integer w.ctl.backlog,.integer w.ctl.safeMode.toNat,
      .integer w.ctl.withdrawalOnly.toNat]
  | .count => .returned [.integer w.state.live]
  | .nextId => .returned [.integer (nextId w.state)]
  | .config => .returned [.asset w.cfg.asset,.account w.cfg.vault,.account w.ctl.oracle,
      .integer w.ctl.withdrawalOnly.toNat,.integer w.settings.required,.integer w.settings.job,
      .integer w.settings.cadence,.integer w.ctl.cap,.integer w.ctl.stale]
  | .terms => .returned [.integer w.ctl.configured.toNat,.integer w.ctl.rate,
      .integer w.ctl.minTerm,.integer w.ctl.maxTerm,.integer w.ctl.minDuration,
      .integer w.ctl.minCount,.quantity w.ctl.minPayout,.integer w.ctl.width]
  | .lifecycle => .returned [.integer w.settings.enabled.toNat,.integer w.settings.period,
      .integer w.settings.limit,.integer w.settings.next,.integer w.settings.cursor,
      .integer w.settings.last,.integer w.settings.processed]
  | .reserve => .returned [.quantity (balance w),.quantity w.state.reserved,
      .quantity (balance w - w.state.reserved),.quantity w.state.premiums,.quantity w.state.settled]
  | .state i => match lookup w.state i.toNat with
    | none => .returned [.integer 0,.decimal 0,.decimal 0,.quantity 0,.integer 0,.integer 0,
        .quantity 0,.quantity 0,.integer 0,.integer 0,.integer 0,.quantity 0]
    | some p => .returned [.integer 1,.decimal p.terms.lower,.decimal p.terms.upper,
        .quantity p.terms.payout,.integer p.terms.duration,.integer p.terms.required,
        .quantity p.terms.notional,.quantity p.terms.premium,.integer p.status,
        .integer p.track.elapsed,.integer p.track.count,.quantity p.paid]
  | .observation i => match lookup w.state i.toNat with
    | none => .aborted 2 19
    | some p => .returned [.decimal p.track.price,.integer p.track.last,
        .integer p.track.attestation,.integer p.track.start]
  | .schedule i => match lookup w.state i.toNat with
    | none => .aborted 2 19
    | some p => .returned [.integer p.opened,.integer p.terms.term,.integer p.terms.duration,
        .integer p.track.armed.toNat,.integer (w.table.index i.toNat)]
  | .window i => match lookup w.state i.toNat with
    | none => .aborted 2 19
    | some p => .returned [.integer p.ready,.integer (if p.ready = 0 then 0 else p.ready + 7200 : Nat)]

set_option maxHeartbeats 2000000 in
theorem returned (ok : CodeCoverImage.Checked x) (w : World n) (q : Query) :
    read x.file w q = some (answer w q) := by
  simp only [read,actual ok,Option.bind_eq_bind,Option.bind_some]
  cases q with
  | main | automation | count | nextId | config | terms | lifecycle => rfl
  | reserve =>
    by_cases yes : balance w > w.state.reserved
    · simp only [select,yes,decide_true]; rfl
    · have zero : balance w - w.state.reserved = 0 := by omega
      simp only [select,decide_eq_false yes,answer,zero]
      rfl
  | state id | observation id | schedule id =>
    simp only [select,Query.key,Option.getD_some,answer]
    cases lookup w.state id.toNat <;> rfl
  | window id =>
    simp only [select,Query.key,Option.getD_some,answer]
    cases lookup w.state id.toNat with
    | none => rfl
    | some p =>
      by_cases zero : p.ready = 0
      · simp only [Option.map_some,zero,beq_self_eq_true,ite_true]; rfl
      · simp only [Option.map_some,show (p.ready == 0) = false by simp [zero],ite_eq_right zero]
        rfl

/-- Storage responses at the owner key. A missing key has one negative
response. A non-policy request makes no owner lookup. -/
def hostOwners (file : CodeImage.File) (w : World n) (q : Query) : Option (List (Option (Fin n))) :=
  (run (CodeCoverBlocks.load file) (select w q)).map fun r =>
    (r.log.filter policyOwnerRead).map fun _ =>
      (lookup w.state (q.key.getD 0).toNat).map Ticket.owner

theorem host (ok : CodeCoverImage.Checked x) (w : World n) (q : Query) :
    hostOwners x.file w q = some (q.key.toList.map fun i => (lookup w.state i.toNat).map Ticket.owner) := by
  obtain ⟨r,hit,_,_,reads,_⟩ := inert ok (select w q)
  simp only [hostOwners,hit,Option.map_some,reads]
  cases q <;> rfl

def stateData (p : Ticket n) :=
  (p.terms.lower,p.terms.upper,p.terms.payout,p.terms.duration,p.terms.required,
   p.terms.notional,p.terms.premium,p.status,p.track.elapsed,p.track.count,p.paid)

def observationData (p : Ticket n) :=
  (p.track.price,p.track.last,p.track.attestation,p.track.start)

def scheduleData (w : World n) (i : Nat) (p : Ticket n) :=
  (p.opened,p.terms.term,p.terms.duration,p.track.armed,w.table.index i)

/-- The exact projection observed on each query. The derived reserve
surplus and push deadline require no additional information. -/
def Same (w v : World n) : Query → Prop
  | .main => True
  | .count => w.state.live = v.state.live
  | .nextId => nextId w.state = nextId v.state
  | .automation => (w.settings.job,w.settings.cadence,w.ctl.cap,w.ctl.backlog,
      w.ctl.safeMode,w.ctl.withdrawalOnly) = (v.settings.job,v.settings.cadence,v.ctl.cap,
      v.ctl.backlog,v.ctl.safeMode,v.ctl.withdrawalOnly)
  | .config => (w.cfg.asset,w.cfg.vault,w.ctl.oracle,w.ctl.withdrawalOnly,w.settings.required,
      w.settings.job,w.settings.cadence,w.ctl.cap,w.ctl.stale) =
      (v.cfg.asset,v.cfg.vault,v.ctl.oracle,v.ctl.withdrawalOnly,v.settings.required,
      v.settings.job,v.settings.cadence,v.ctl.cap,v.ctl.stale)
  | .lifecycle => (w.settings.enabled,w.settings.period,w.settings.limit,w.settings.next,
      w.settings.cursor,w.settings.last,w.settings.processed) =
      (v.settings.enabled,v.settings.period,v.settings.limit,v.settings.next,v.settings.cursor,
      v.settings.last,v.settings.processed)
  | .terms => (w.ctl.configured,w.ctl.rate,w.ctl.minTerm,w.ctl.maxTerm,w.ctl.minDuration,
      w.ctl.minCount,w.ctl.minPayout,w.ctl.width) = (v.ctl.configured,v.ctl.rate,v.ctl.minTerm,
      v.ctl.maxTerm,v.ctl.minDuration,v.ctl.minCount,v.ctl.minPayout,v.ctl.width)
  | .reserve => (balance w,w.state.reserved,w.state.premiums,w.state.settled) =
      (balance v,v.state.reserved,v.state.premiums,v.state.settled)
  | .state id => (lookup w.state id.toNat).map stateData = (lookup v.state id.toNat).map stateData
  | .observation id => (lookup w.state id.toNat).map observationData =
      (lookup v.state id.toNat).map observationData
  | .schedule id => (lookup w.state id.toNat).map (scheduleData w id.toNat) =
      (lookup v.state id.toNat).map (scheduleData v id.toNat)
  | .window id => (lookup w.state id.toNat).map Ticket.ready = (lookup v.state id.toNat).map Ticket.ready

private theorem cast_eq (a b : Nat) : (a : Int) = (b : Int) ↔ a = b := by omega

private theorem bit_eq (a b : Bool) : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide

variable {w v : World n}

theorem disclosure (q : Query) : answer w q = answer v q ↔ Same w v q := by
  cases q with
  | main | count | nextId | automation | config | lifecycle | terms =>
    simp [answer,Same,cast_eq,bit_eq]
  | state id | observation id | schedule id =>
    cases left : lookup w.state id.toNat <;> cases right : lookup v.state id.toNat <;>
      simp [answer,Same,left,right,stateData,observationData,scheduleData,cast_eq,bit_eq]
  | reserve =>
    simp [answer,Same]
    intro a b
    rw [a,b]
    simp
  | window id =>
    cases left : lookup w.state id.toNat <;> cases right : lookup v.state id.toNat <;>
      simp [answer,Same,left,right,cast_eq]
    intro h
    rw [h]

theorem exactView (left : CodeCoverImage.Checked x) (right : CodeCoverImage.Checked y)
    (q : Query) : read x.file w q = read y.file v q ↔ Same w v q := by
  rw [returned left,returned right,Option.some.injEq,disclosure]

inductive Plan (n : Nat) where
  | done
  | ask (q : Query) (next : Option (Reply n) → Plan n)

def collect (file : CodeImage.File) (w : World n) : Plan n → List (Query × Option (Reply n))
  | .done => []
  | .ask q next =>
    let r := read file w q
    (q,r) :: collect file w (next r)

/-- The next public query may be chosen from any preceding replies,
including the PolicyMissing error. Both snapshots stay fixed. -/
theorem adaptive (left : CodeCoverImage.Checked x) (right : CodeCoverImage.Checked y)
    (plan : Plan n) : collect x.file w plan = collect y.file v plan ↔
      ∀ q ∈ (collect x.file w plan).map Prod.fst, Same w v q := by
  induction plan with
  | done => simp [collect]
  | ask q next ih =>
    simp only [collect,List.cons.injEq,Prod.mk.injEq,true_and,List.map_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨same,tail⟩
      rw [← same] at tail
      exact ⟨(exactView left right q).mp same,(ih _).mp tail⟩
    · rintro ⟨same,tail⟩
      have eq := (exactView (w := w) (v := v) left right q).mpr same
      rw [← eq]
      exact ⟨rfl,(ih _).mpr tail⟩

/-- Compare two snapshots, without asserting such a change is an
authorized state transition. Every stored policy may have a different
owner and any other ledger balance may change. -/
def replace (w : World n) (admin : Fin n) (who : Ticket n → Fin n) (ledger : Ledger.State n) :=
  {w with cfg := {w.cfg with owner := admin}
          state := {w.state with ledger,book := w.state.book.map fun (p : Ticket n) => {p with owner := who p}}}

private theorem atPolicy (w : World n) (admin : Fin n) (who : Ticket n → Fin n)
    (ledger : Ledger.State n) (id : Nat) :
    lookup (replace w admin who ledger).state id =
      (lookup w.state id).map fun p => {p with owner := who p} := by
  by_cases pos : id > 0 <;> simp [lookup,replace,pos]

theorem hidden (ok : CodeCoverImage.Checked x) (w : World n) (admin : Fin n)
    (who : Ticket n → Fin n) (ledger : Ledger.State n)
    (reserve : ledger.balance w.cfg.asset w.cfg.vault = balance w) (plan : Plan n) :
    collect x.file w plan = collect x.file (replace w admin who ledger) plan := by
  apply (adaptive ok ok plan).mpr
  intro q _
  cases q with
  | main => trivial
  | reserve =>
    have eq : balance (replace w admin who ledger) = balance w := reserve
    rw [Same,eq]
    rfl
  | nextId => simp [Same,nextId,replace]
  | config | count | terms | automation | lifecycle => rfl
  | state id | observation id | schedule id | window id =>
    simp only [Same,atPolicy]
    cases lookup w.state id.toNat <;> rfl

/-- The storage host can distinguish that same change on a queried
policy. The contract checks presence on all four policy views. -/
theorem hostDistinguishes (ok : CodeCoverImage.Checked x) (w : World n) (admin : Fin n)
    (who : Ticket n → Fin n) (ledger : Ledger.State n)
    {q : Query} {id : Int} {p : Ticket n} (key : q.key = some id)
    (seen : lookup w.state id.toNat = some p) (changed : p.owner ≠ who p) :
    hostOwners x.file w q ≠ hostOwners x.file (replace w admin who ledger) q := by
  rw [host ok,host ok,key]
  simp [atPolicy,seen,changed]

end SoraSwap.CodeCoverViews

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedAdmin

/-!
The five executor views are interpreted with arbitrary caller flags and
comparison replies. Only the current contract subject and the indicated
public fields enter their responses. Together the views reveal the whole
executor store, including the stored executor account. The runtime subject
is returned separately and need not match the stored account in this model.
-/
namespace SoraSwap.CodeSeedViews
open CodePolicy (Loaded)
open CodeImage (File)
open CodeSeedMachine (Event Cell Result)
open CodeSeedBlocks (Action actions)
open CodeSeedGuards (Input inspect actual)
open CodeSeedAdmin (Value Assignment Store storage bit)

inductive View where
  | subject | config | state | main | count
  deriving DecidableEq, Repr

def views : List View := [.subject,.config,.state,.main,.count]

def View.action : View → Action
  | .subject => .subject
  | .config => .config
  | .state => .state
  | .main => .main
  | .count => .count

def View.slots : View → List (Nat × Nat)
  | .subject => []
  | .config => [(4,5),(6,7),(8,7),(0,1),(9,1),(10,1),(11,1),(12,13)]
  | .state => [(18,13),(21,20),(22,20),(23,20),(24,13)]
  | .main => [(16,13)]
  | .count => [(18,13)]

def View.keys (v : View) := v.slots.map Prod.fst

def View.cells (v : View) : List Cell :=
  match v with
  | .subject => [.subject]
  | _ => v.keys.map Cell.field

def View.result (v : View) : Result := ⟨.returned v.cells,v.keys.map Event.lookup⟩

def View.input (v : View) : Input := {method := .root v.action}

variable {n : Nat} {x y : Loaded}

theorem coverage :
    views.map View.action = actions.filter (fun a =>
      a != .initSeed && a != .pause && a != .permission && a != .seed) ∧
    views.Nodup ∧ ∀ v, v ∈ views := by
  refine ⟨rfl,by decide,fun v => ?_⟩
  cases v <;> decide

theorem openAccess {files : List Loaded} {entries : List AssetAccess.Entry}
    (ok : CodeSeedImage.Bundle files entries) (v : View) :
    ((entries.filter fun e => e.name == CodeSeedBlocks.owner ++ "." ++ v.action.name).map
      fun e => (e.mutable,e.role)) = [(false,.anyone)] := by
  have access := ok.roles v.action
  cases v <;> exact access

theorem frame (ok : CodeSeedImage.Checked x) (v : View) (i : Input)
    (root : i.method = .root v.action) :
    inspect x.file i = some v.result := by
  rw [actual ok,CodeSeedGuards.select,root]
  cases v <;> rfl

theorem inert (ok : CodeSeedImage.Checked x) (v : View) (i : Input)
    (root : i.method = .root v.action) :
    ∃ r, inspect x.file i = some r ∧ r.log = v.keys.map Event.lookup ∧
      (CodeSeedDecode.effects r).log = [] ∧ r.final = .returned v.cells ∧
      v.cells.length = v.action.width :=
  ⟨_,frame ok v i root,rfl,by cases v <;> rfl,rfl,by cases v <;> rfl⟩

def resolve (s : Store n) (subject : Fin n) : Cell → Option (Value n)
  | .subject => some (.account subject)
  | .field key => ((storage s).lookup key).map Prod.snd
  | _ => none

def lookup (s : Store n) : Event → Option (Assignment n)
  | .lookup key => do return (key,← (storage s).lookup key)
  | _ => none

structure Reply (n : Nat) where
  values : List (Value n)
  reads : List (Assignment n)
  deriving DecidableEq, Repr

def observe (file : File) (s : Store n) (subject : Fin n) (i : Input) : Option (Reply n) := do
  let r ← inspect file i
  let .returned out := r.final | none
  return ⟨← out.mapM (resolve s subject),← r.log.mapM (lookup s)⟩

def read (file : File) (s : Store n) (subject : Fin n) (v : View) :=
  observe file s subject v.input

def display (s : Store n) (subject : Fin n) : View → List (Value n)
  | .subject => [.account subject]
  | .config => [.bytes s.config.pool,.asset s.config.base,.asset s.config.quote,
      .account s.config.owner,.account s.config.guardian,.account s.config.executor,
      .account s.config.factory,.integer s.paused.toNat]
  | .state => [.integer s.totals.count,.quantity s.totals.base,.quantity s.totals.quote,
      .quantity s.totals.shares,.integer s.slot]
  | .main => [.integer s.initialized.toNat]
  | .count => [.integer s.totals.count]

/-- Every observed storage value also goes to the caller in the same order.
Execution account is supplied by the context and has no storage lookup. -/
def report (v : View) (out : List (Value n)) : Reply n :=
  ⟨out,v.slots.zipWith (fun (key,tag) val => (key,tag,val)) out⟩

theorem observed (ok : CodeSeedImage.Checked x) (s : Store n) (subject : Fin n)
    (v : View) (i : Input) (root : i.method = .root v.action) :
    observe x.file s subject i = some (report v (display s subject v)) := by
  rw [observe,frame ok v i root]
  cases v <;> rfl

theorem exactRead (ok : CodeSeedImage.Checked x) (s : Store n) (subject : Fin n) (v : View) :
    read x.file s subject v = some (report v (display s subject v)) :=
  observed ok s subject v v.input rfl

theorem same (a : CodeSeedImage.Checked x) (b : CodeSeedImage.Checked y)
    (s t : Store n) (p q : Fin n) (v : View) :
    read x.file s p v = read y.file t q v ↔ display s p v = display t q v := by
  rw [exactRead a,exactRead b,Option.some.injEq]
  exact ⟨fun h => congrArg Reply.values h,fun h => congrArg (report v) h⟩

/-- Reconstruct the typed state using only public caller return values.
The count view is redundant. -/
def recover (answers : View → Option (List (Value n))) : Option (Store n × Fin n) := do
  let [.account subject] ← answers .subject | none
  let [.integer active] ← answers .main | none
  let [.bytes pool,.asset base,.asset quote,.account owner,.account guardian,
      .account executor,.account factory,.integer paused] ← answers .config | none
  let [.integer count,.quantity totalBase,.quantity totalQuote,.quantity shares,
      .integer slot] ← answers .state | none
  return (⟨⟨owner,guardian,executor,factory,pool,base,quote⟩,← bit active,← bit paused,
    ⟨count,totalBase,totalQuote,shares⟩,slot⟩,subject)

theorem publicStore (ok : CodeSeedImage.Checked x) (s : Store n) (subject : Fin n) :
    recover (fun v => (read x.file s subject v).map Reply.values) = some (s,subject) := by
  simp only [exactRead ok]
  obtain ⟨_,a,p,_,_⟩ := s
  cases a <;> cases p <;> rfl

theorem indistinguishable (a : CodeSeedImage.Checked x) (b : CodeSeedImage.Checked y)
    (s t : Store n) (p q : Fin n) :
    (∀ v, read x.file s p v = read y.file t q v) ↔ s = t ∧ p = q := by
  constructor
  · intro eq
    have yes := publicStore a s p
    simp only [eq,publicStore b,Option.some.injEq,Prod.mk.injEq] at yes
    exact ⟨yes.1.symm,yes.2.symm⟩
  · rintro ⟨rfl,rfl⟩ v
    exact (same a b s s p p v).2 rfl

abbrev History (n : Nat) := List (View × Reply n)
abbrev Choose (n : Nat) := History n → Option View

def session (query : View → Option (Reply n)) (choose : Choose n) :
    Nat → History n → Option (History n)
  | 0,seen => some seen
  | k+1,seen => do
    let some v := choose seen | return seen
    let response ← query v
    session query choose k (seen ++ [(v,response)])

/-- Adaptive observers see equal replies and storage reads whenever every
view they may choose has equal public outputs. This permits differences
in omitted fields, for example the total shares for a count-only reader. -/
theorem adaptive (a : CodeSeedImage.Checked x) (b : CodeSeedImage.Checked y)
    (s t : Store n) (p q : Fin n) (choose : Choose n)
    (equal : ∀ seen v, choose seen = some v → display s p v = display t q v)
    (fuel : Nat) (seen : History n) :
    session (read x.file s p) choose fuel seen =
      session (read y.file t q) choose fuel seen := by
  induction fuel generalizing seen with
  | zero => simp only [session]
  | succ k ih =>
    rw [session,session]
    cases chose : choose seen with
    | none => rfl
    | some v =>
      simp only [(same a b s t p q v).2 (equal seen v chose),ih]

open CodeSeedAdmin (Book Call commit immutable permission)
variable {α : Type} [DecidableEq α]

/-- Arbitrary management calls preserve the execution subject supplied to
the observer, the initialization bit and the aggregates. Of the five
responses only the configuration view can reflect a pause change. -/
theorem managed (ok : CodeSeedImage.Checked x) (s : Book n α) (rs : List (Call n α))
    (p : Fin n) (v : View) (other : v ≠ .config) :
    read x.file (rs.foldl (commit x.file) s).store p v = read x.file s.store p v := by
  apply (same ok ok _ _ _ _ _).2
  obtain ⟨_,start,totals,last⟩ := immutable x.file s rs
  cases v <;> first | contradiction | rfl | simp only [display,start,totals,last]

/-- Even an adaptive reader of all views cannot distinguish histories
of permission updates from no updates by these replies and reads alone.
The permission host separately receives the original payload. -/
theorem permissions (ok : CodeSeedImage.Checked x) (s : Book n α) (rs : List (Call n α))
    (only : ∀ r ∈ rs, ∃ payload enabled, r.request = .permission payload enabled)
    (p : Fin n) (choose : Choose n) (fuel : Nat) :
    session (read x.file (rs.foldl (commit x.file) s).store p) choose fuel [] =
      session (read x.file s.store p) choose fuel [] := by
  have fixed : (rs.foldl (commit x.file) s).store = s.store := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,ih _ (fun y hy => only y (List.mem_cons_of_mem _ hy))]
      obtain ⟨h,q,b⟩ := r
      obtain ⟨payload,enabled,yes⟩ := only _ List.mem_cons_self
      change q = _ at yes
      subst q
      exact (permission ok s h payload enabled b).1
  rw [fixed]

end SoraSwap.CodeSeedViews

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xJournal

/-!
The public fields of committed hub operations can reveal the ledger
changes. Characterize this disclosure separately from checks for secrets.
Reconstruction is an observation of already admitted operations.
-/
namespace SoraSwap.CodeC10N3xPublicLog
open CodeC10N3xCaller (Certified)
open CodeC10N3xJournal (Snapshot Attempt run applied applyCall update)
open CodeC10N3xDisclosure (History combine packet)
open CodeC10N3xBatch (extra)
open CodeC10Policy (Loaded)
open CodeC10Privacy (Packet)
open CodePublicFrame (Names Reader recover render)
open N3xExecution.Projection
open Ledger (Op)
open CodeQuoteEval (Scales)

variable {n : Nat} {x : Loaded} {c : Config n} {sc : Nat → Option Nat}
  {s : Snapshot n} {xs : List (Attempt n)} {names : Names n} {r : Reader n} {scope : String}
  {op : Op n} {ops : List (Op n)}

def frame (p : Packet) : CodePublicFrame.Packet := (p.1,p.2.map Prod.snd)
def publication (p : Packet) : CodePublicFrame.Packet := (p.1,p.2.map Prod.fst)

def available (q : Nat) := ∃ text, AssetNumber.quantity text = some q

/-- Require resolutions only for identifiers actually displayed. -/
def Readable (r : Reader n) (names : Names n) (op : Op n) :=
  r.asset (names.asset op.asset) = some op.asset ∧
    match op.action with
    | .transfer src dst q =>
      r.account (names.account src) = some src ∧ r.account (names.account dst) = some dst ∧ available q
    | .mint user q | .burn user q => r.account (names.account user) = some user ∧ available q
    | .registerOnce => True

theorem parses {q : Nat} (possible : available q) :
    AssetNumber.quantity (AssetNumber.magnitude q) = some q := by
  obtain ⟨text,ok⟩ := possible
  obtain ⟨_,_,_,_,_,_,repr⟩ := AssetNumber.quantity_exact ok
  rwa [repr]

theorem channels (names : Names n) (scope : String) (op : Op n) :
    publication (packet names scope op) = frame (packet names scope op) ∧
    frame (packet names scope op) = render names op (extra scope op) := by
  exact ⟨rfl,rfl⟩

theorem restore (valid : Readable r names op) (principal : op.action ≠ .registerOnce) :
    recover r (frame (packet names scope op)) = some op := by
  rw [(channels names scope op).2]
  obtain ⟨asset,action⟩ := op
  cases action with
  | registerOnce => contradiction
  | transfer =>
    obtain ⟨coin,src,dst,q⟩ := valid
    simp [extra,render,AssetTrace.kind,recover,coin,src,dst,parses q]
  | mint | burn =>
    obtain ⟨coin,user,q⟩ := valid
    simp [render,AssetTrace.kind,recover,coin,user,parses q]

theorem principal {ctx : Context n} {b : Book} {input : Input n} {p : Plan n}
    (ready : prepare c ctx b input = some p) (mem : op ∈ p.ops) :
    op.action ≠ .registerOnce := by
  rw [← CodeC10N3xBatch.lines ready] at mem
  cases input <;>
    simp only [CodeC10N3xBatch.batch,CodeC10N3xBatch.send,N3xLedger.move] at mem <;>
    repeat' first | split at mem
  all_goals simp at mem
  all_goals grind

theorem replay (ok : Certified x) (precision : Scales c sc) :
    let out := run x.file c sc s xs
    CodePublicLog.replay s.ledger out.ops = some out.final.ledger ∧
      ∀ op ∈ out.ops, op.action ≠ .registerOnce := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,by simp [run]⟩
  | cons a rest ih =>
    rw [run]
    cases h : applyCall x.file c sc s a with
    | none => exact ih
    | some pair =>
      obtain ⟨p,m⟩ := pair
      obtain ⟨prep,posted⟩ := N3xExecution.executed.mp (applied ok precision h)
      obtain ⟨tail,valid⟩ := ih (s := update s a p m)
      exact ⟨(CodePublicLog.forget posted).trans tail,
        fun _ mem => (List.mem_append.mp mem).elim (principal prep) (valid _)⟩

theorem decode (available : ∀ op ∈ ops, Readable r names op)
    (types : ∀ op ∈ ops, op.action ≠ .registerOnce) :
    CodePublicLog.decode r ((ops.map (packet names scope)).map frame) = some ops := by
  unfold CodePublicLog.decode
  induction ops with
  | nil => rfl
  | cons o rest ih =>
    have eq := restore (scope := scope) (available o List.mem_cons_self) (types o List.mem_cons_self)
    rw [List.map_cons,List.map_cons,List.mapM_cons,eq,ih
      (fun _ h => available _ (List.mem_cons_of_mem _ h))
      (fun _ h => types _ (List.mem_cons_of_mem _ h))]
    rfl

theorem reconstruct (ok : Certified x) (precision : Scales c sc)
    (labels : ∀ op ∈ (run x.file c sc s xs).ops, Readable r names op) (scope : String) :
    let out := run x.file c sc s xs
    ∃ records qs, History x (out.ops.map (packet names scope)) records ∧
      records.mapM combine = some qs ∧ qs.map publication = qs.map frame ∧
      CodePublicLog.decode r (qs.map frame) = some out.ops ∧
      CodePublicLog.reconstruct r s.ledger (qs.map publication) = some out.final.ledger := by
  intro out
  obtain ⟨records,hist,eq⟩ := CodeC10N3xJournal.recorded (s := s) (xs := xs) ok precision names scope
  obtain ⟨ran,types⟩ := replay (s := s) (xs := xs) ok precision
  have both : (out.ops.map (packet names scope)).map publication =
      (out.ops.map (packet names scope)).map frame := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun op _ => (channels names scope op).1)
  have read := decode (scope := scope) labels types
  refine ⟨records,_,hist,eq,both,read,?_⟩
  rw [both,CodePublicLog.reconstruct,read,Option.bind_some]
  exact ran

/-- Fixed names and transfer scope. The structured packets reveal
exactly the ordered public operations under the stated decoding
conditions. This equivalence is independent of the signer population. -/
theorem exact {y : Loaded} {d : Config n} {other : Nat → Option Nat}
    {t : Snapshot n} {ys : List (Attempt n)}
    (one : Certified x) (first : Scales c sc)
    (two : Certified y) (second : Scales d other)
    (left : ∀ op ∈ (run x.file c sc s xs).ops, Readable r names op)
    (right : ∀ op ∈ (run y.file d other t ys).ops, Readable r names op) (scope : String) :
    let a := (run x.file c sc s xs).ops
    let b := (run y.file d other t ys).ops
    a.map (packet names scope) = b.map (packet names scope) ↔ a = b := by
  intro a b
  constructor
  · intro eq
    have l := decode (scope := scope) left (replay one first).2
    have k := decode (scope := scope) right (replay two second).2
    rw [eq,k] at l
    exact (Option.some.inj l).symm
  · exact congrArg _

end SoraSwap.CodeC10N3xPublicLog

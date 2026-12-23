/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochCapacity
import SoraSwap.CodeEpochFill

/-! Persistence of the four immutable order fields across successful
auction caller traces. A natural number indexes each order name, preserving
name equality. The projection assumes the indicated actor and arguments,
an accurate pre-commit owner lookup, atomic application of the logged
writes and no other writers. The log
summarizes nested calls. It covers the first scanned slot for a fill.
Cancellation and settlement retain the order even when its slot is reused. -/
namespace SoraSwap.CodeEpochFields
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (Action load)
open CodeC10Policy (Loaded)
open CodeEpochSettle (Source Skip)

inductive Field where
  | owner | side | amount | limit
  deriving DecidableEq, Repr

abbrev Row := Field → Option Nat
abbrev Store := Nat → Row
def empty : Store := fun _ _ => none

structure Submission where
  id : Nat
  actor : Nat
  bid : Bool
  amount : Nat
  limit : Nat
  deriving DecidableEq, Repr

def Submission.row (a : Submission) : Row
  | .owner => some a.actor
  | .side => some (if a.bid then 1 else 2)
  | .amount => some a.amount
  | .limit => some a.limit

inductive Operation where
  | submit (a : Submission) (reuse : Bool)
  | cancel (id : Nat) (bid : Bool)
  | refund (id : Nat) (src : Source) (bid : Bool) (reason : Skip)
  | fill (id : Nat) (src : Source) (bid : Bool)

def Operation.entry : Operation → Action
  | .submit .. => .submit
  | .cancel .. => .cancel
  | .refund .. | .fill .. => .settle

def Operation.reference : Operation → Host
  | .submit a reuse => CodeEpochSubmit.replies a.bid reuse true
  | .cancel _ bid => CodeEpochCancel.replies bid
  | .refund _ src bid reason => CodeEpochSettle.replies src bid reason
  | .fill _ src bid => CodeEpochFill.answers src bid true

def Operation.trace : Operation → Result
  | .submit a reuse => CodeEpochSubmit.submitted a.bid reuse
  | .cancel _ bid => CodeEpochCancel.cancelled bid
  | .refund _ src bid reason => CodeEpochSettle.full src bid reason
  | .fill _ src bid => CodeEpochFill.filled src bid

def ownerLookup := Event.lookup (key 8)

/-- Only the existence test on the submitting ID is needed for persistence.
It is evaluated against the current store, before any write of this submission. -/
def Consistent (s : Store) (h : Host) : Operation → Prop
  | .submit a _ => h ownerLookup = some (s a.id .owner).isSome
  | _ => True

/-- Keep every write to the four fields regardless of its key and value.
An unexpected shape is rejected by the decoder below. -/
def relevant : Event → Bool
  | .write (.key i _) _ | .write (.lit i) _ => [8,20,64,60].contains i
  | .write .. => true
  | _ => false

def decode : Event → Option Field
  | .write (.key 8 (.encoded 7 .id)) (.encoded 11 .authority) => some .owner
  | .write (.key 20 (.encoded 7 .id)) (.encoded 1 .side) => some .side
  | .write (.key 64 (.encoded 7 .id)) (.encoded 27 .qty) => some .amount
  | .write (.key 60 (.encoded 7 .id)) (.encoded 1 .limit) => some .limit
  | _ => none

def project (r : Result) := (r.log.filter relevant).mapM decode

def write (a : Submission) (s : Store) (k : Field) : Store :=
  fun i f => if i = a.id ∧ f = k then a.row k else s i f

def applyLog (s : Store) (op : Operation) (r : Result) : Option Store := do
  let .returned _ := r.final | none
  let fields ← project r
  match op with
  | .submit a _ => return fields.foldl (write a) s
  | _ =>
    guard fields.isEmpty
    return s

def commit (x : Loaded) (s : Store) (op : Operation) (h : Host) : Option Store := do
  let r ← invoke (load x.file) (.root op.entry) h
  applyLog s op r

variable {x : Loaded} {s t : Store} {op : Operation} {h : Host}
  {a : Submission} {reuse : Bool}

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem replay (ok : CodeEpochImage.Checked x)
    (answers : Agrees h op.reference op.trace) :
    invoke (load x.file) (.root op.entry) h = some op.trace := by
  cases op with
  | submit => exact CodeEpochSubmit.replay ok _ _ answers
  | cancel => exact CodeEpochCancel.replay ok _ answers
  | refund => exact CodeEpochSettle.replay ok _ _ _ answers
  | fill => exact CodeEpochFill.replay ok _ _ answers

def all : List Field := [.owner,.side,.amount,.limit]

theorem writes (op : Operation) :
    project op.trace = some (match op with | .submit .. => all | _ => []) ∧
    ∃ values, op.trace.final = .returned values := by
  cases op with
  | submit a r =>
    simp only [Operation.trace]
    refine ⟨?_,[.raw 0],rfl⟩
    cases a.bid <;> cases r <;> decide +kernel
  | cancel i b =>
    simp only [Operation.trace]
    refine ⟨?_,[.raw 0],rfl⟩
    cases b <;> decide +kernel
  | refund i src b why =>
    simp only [Operation.trace]
    refine ⟨?_,[CodeEpochSettle.zero],rfl⟩
    cases src <;> cases b <;> cases why <;> decide +kernel
  | fill i src b =>
    simp only [Operation.trace]
    refine ⟨?_,[if b then CodeEpochFill.baseOut else CodeEpochFill.quote],rfl⟩
    cases src <;> cases b <;> decide +kernel

def install (s : Store) (a : Submission) : Store :=
  fun id => if id = a.id then a.row else s id

def update (s : Store) : Operation → Store
  | .submit a _ => install s a
  | _ => s

theorem atomic (s : Store) (op : Operation) :
    applyLog s op op.trace = some (update s op) := by
  obtain ⟨fields,values,returned⟩ := writes op
  unfold applyLog
  rw [returned]
  simp only [fields,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  cases op with
  | submit a reuse =>
    apply congrArg some
    funext i k
    by_cases same : i = a.id <;> cases k <;>
      simp [write,all,install,update,same]
  | cancel | refund | fill => rfl

theorem applied (ok : CodeEpochImage.Checked x) (s : Store)
    (answers : Agrees h op.reference op.trace) :
    commit x s op h = some (update s op) := by
  unfold commit
  rw [replay ok answers]
  exact atomic s op

def Step (x : Loaded) (s : Store) (op : Operation) (t : Store) : Prop :=
  ∃ h : Host, Agrees h op.reference op.trace ∧ Consistent s h op ∧ commit x s op h = some t

theorem next (ok : CodeEpochImage.Checked x) (ran : Step x s op t) :
    t = update s op := by
  obtain ⟨_,answers,_,done⟩ := ran
  exact Option.some.inj (done.symm.trans (applied ok s answers))

theorem checkedBeforeFunding (bid reuse : Bool) :
    ownerLookup ∈ (CodeEpochSubmit.submitted bid reuse).log ∧
    ((CodeEpochSubmit.submitted bid reuse).log.takeWhile (· != ownerLookup)).all
      (fun ev => match ev with
        | .write .. | .call _ .move _ | .payment .. => false
        | _ => true) = true := by
  cases bid <;> cases reuse <;> decide +kernel

theorem fresh (ran : Step x s (.submit a reuse) t) : s a.id .owner = none := by
  obtain ⟨host,answers,consistent,_⟩ := ran
  have checked : some false = host ownerLookup :=
    answers ownerLookup (checkedBeforeFunding a.bid reuse).1 rfl
  change host ownerLookup = some (s a.id .owner).isSome at consistent
  rw [consistent] at checked
  cases value : s a.id .owner <;> simp_all

/-- The projection admits each covered execution when its reference
answers are consistent. This only models the four fields. The reference
answers supply all other checks including authority and lifecycle. -/
theorem witnessed (ok : CodeEpochImage.Checked x) (s : Store) (op : Operation)
    (consistent : Consistent s op.reference op) : Step x s op (update s op) := by
  have answers : Agrees op.reference op.reference op.trace := fun _ _ _ => rfl
  exact ⟨op.reference,answers,consistent,applied ok s answers⟩

/-- The same ID cannot be reused, even if a free order slot is available.
The other submission checks up to the owner lookup are assumed successful. -/
theorem duplicate (ok : CodeEpochImage.Checked x) (s : Store)
    (present : (s a.id .owner).isSome)
    (consistent : Consistent s h (.submit a reuse))
    (prefixOK : ∀ e ∈ CodeEpochSubmit.checks a.bid, e ≠ ownerLookup →
      CodeEpochReplay.query e → CodeEpochSubmit.replies a.bid false false e = h e) :
    invoke (load x.file) (.root .submit) h = some (stopWith 23 (CodeEpochSubmit.checks a.bid)) ∧
    commit x s (.submit a reuse) h = none := by
  have aborted := CodeEpochSubmit.duplicate (h := h) ok a.bid (by
    intro e mem ask
    simp [stopWith] at mem
    rcases mem with hit | rfl
    · by_cases same : e = ownerLookup
      · subst e
        change h ownerLookup = some (s a.id .owner).isSome at consistent
        rw [consistent,present]
        rfl
      · exact prefixOK e hit same ask
    · contradiction)
  refine ⟨aborted,?_⟩
  unfold commit
  rw [Operation.entry,aborted]
  rfl

inductive Runs (x : Loaded) : Store → List Operation → Store → Prop where
  | nil (s : Store) : Runs x s [] s
  | cons {s t u : Store} {op : Operation} {ops : List Operation} :
      Step x s op t → Runs x t ops u → Runs x s (op :: ops) u

def Reachable (x : Loaded) (ops : List Operation) (t : Store) := Runs x empty ops t

variable {ops : List Operation} {id : Nat} {k : Field}

theorem separate (ok : CodeEpochImage.Checked x) (ran : Step x s (.submit a reuse) t)
    (other : id ≠ a.id) : t id = s id := by
  rw [next ok ran]
  simp [update,install,other]

theorem stable (ok : CodeEpochImage.Checked x) (ran : Step x s op t)
    (present : (s id .owner).isSome) : t id = s id := by
  cases op with
  | submit a reuse =>
    apply separate ok ran
    intro same
    subst id
    simp [fresh ran] at present
  | cancel | refund | fill => rw [next ok ran]; rfl

theorem retained (ok : CodeEpochImage.Checked x) (ran : Runs x s ops t)
    (present : (s id .owner).isSome) : t id = s id := by
  induction ran with
  | nil => rfl
  | cons step _ ih =>
    have row := stable ok step present
    exact (ih (by rwa [row])).trans row

/-- Each successful submission still determines its entire immutable
row at the end of every covered continuation, regardless of slot reuse. -/
theorem submitted (ok : CodeEpochImage.Checked x) (ran : Runs x s ops t)
    (mem : Operation.submit a reuse ∈ ops) : t a.id = a.row := by
  induction ran with
  | nil => simp at mem
  | cons step tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have row := next ok step
      rw [retained ok tail (by rw [row]; simp [update,install,Submission.row])]
      simp [row,update,install]
    · exact ih later

def submittedID : Operation → Option Nat
  | .submit a _ => some a.id
  | _ => none

theorem freeBefore (ok : CodeEpochImage.Checked x) (ran : Runs x s ops t)
    (mem : id ∈ ops.filterMap submittedID) : s id .owner = none := by
  induction ran with
  | nil => simp at mem
  | @cons first middle last op rest step tail ih =>
    cases op with
    | submit a reuse =>
      simp only [List.filterMap_cons,submittedID,List.mem_cons] at mem
      rcases mem with same | later
      · rw [same]; exact fresh step
      · by_cases same : id = a.id
        · rw [same]; exact fresh step
        · have miss := ih later
          rwa [separate ok step same] at miss
    | cancel | refund | fill =>
      have miss := ih (by simpa [submittedID] using mem)
      rw [next ok step] at miss
      exact miss

theorem unique (ok : CodeEpochImage.Checked x) (ran : Runs x s ops t) :
    (ops.filterMap submittedID).Nodup := by
  induction ran with
  | nil => simp
  | @cons first middle last op rest step tail ih =>
    cases op with
    | submit a reuse =>
      simp only [List.filterMap_cons,submittedID,List.nodup_cons]
      refine ⟨?_,ih⟩
      intro mem
      have miss := freeBefore ok tail mem
      simp [next ok step,update,install,Submission.row] at miss
    | cancel | refund | fill => exact ih

theorem origin (ok : CodeEpochImage.Checked x) (ran : Runs x s ops t)
    (held : (t id k).isSome) :
    (s id k).isSome ∨ ∃ a reuse, Operation.submit a reuse ∈ ops ∧ a.id = id := by
  induction ran with
  | nil => exact Or.inl held
  | @cons first middle last op rest step tail ih =>
    rcases ih held with old | ⟨a,r,mem,eq⟩
    · cases op with
      | submit a reuse =>
        by_cases same : id = a.id
        · exact Or.inr ⟨a,reuse,List.mem_cons_self,same.symm⟩
        · exact Or.inl (by rwa [separate ok step same] at old)
      | cancel | refund | fill =>
        rw [next ok step] at old
        exact Or.inl old
    · exact Or.inr ⟨a,r,List.mem_cons_of_mem _ mem,eq⟩

/-- Any of the four fields witnesses a prior submission. A partially
populated row is impossible in the reachable projection. -/
theorem complete (ok : CodeEpochImage.Checked x) (ran : Reachable x ops t)
    (held : (t id k).isSome) :
    ∃ a reuse, Operation.submit a reuse ∈ ops ∧ a.id = id ∧ t id = a.row := by
  rcases origin ok ran held with miss | ⟨a,r,mem,eq⟩
  · contradiction
  · exact ⟨a,r,mem,eq,by rw [← eq]; exact submitted ok ran mem⟩

theorem noMissing (ok : CodeEpochImage.Checked x) (ran : Reachable x ops t)
    (held : (t id k).isSome) (field : Field) : (t id field).isSome := by
  obtain ⟨a,_,_,_,eq⟩ := complete ok ran held
  rw [eq]
  cases field <;> rfl

theorem invariant (ok : CodeEpochImage.Checked x) (ran : Reachable x ops t) :
    (ops.filterMap submittedID).Nodup ∧
    (∀ a reuse, Operation.submit a reuse ∈ ops → t a.id = a.row) ∧
    (∀ i k, (t i k).isSome →
      ∃ a reuse, Operation.submit a reuse ∈ ops ∧ a.id = i ∧ t i = a.row) ∧
    (∀ i, (t i .owner).isSome → (t i .limit).isSome) :=
  ⟨unique ok ran,fun _ _ mem => submitted ok ran mem,
    fun _ _ held => complete ok ran held,fun _ held => noMissing ok ran held .limit⟩

open CodeEpochCapacity (readSide readLimit readAmount book comparison flag)

def Reads (h : Host) (s : Store) (id : Nat) :=
  h readSide = some (s id .side).isSome ∧ h readLimit = some (s id .limit).isSome

/-- When the helper reads this projection the missing-field defaults
cannot be used. The host may still omit a later comparison response. -/
theorem noDefault (ok : CodeEpochImage.Checked x) (ran : Reachable x ops t)
    (held : (t id k).isSome) (reads : Reads h t id) :
    h readSide = some true ∧ h readLimit = some true := by
  rw [Reads,noMissing ok ran held .side,noMissing ok ran held .limit] at reads
  exact reads

theorem principal (ok : CodeEpochImage.Checked x) (ran : Reachable x ops t)
    (held : (t id k).isSome) (read : h readAmount = some (t id .amount).isSome) :
    invoke (load x.file) .amount h = some amountLog := by
  rw [CodeEpochCapacity.amount ok h,read,noMissing ok ran held .amount]
  rfl

/-- Status is independent of the immutable fields and never consulted
by crossing_side. The caller checks it separately. -/
def Submission.slot (a : Submission) (status : Nat) : AuctionSettlement.Slot :=
  ⟨a.bid,a.amount,a.limit,status⟩

theorem crossing (ok : CodeEpochImage.Checked x) (ran : Reachable x ops t)
    (held : (t id k).isSome) (e : AuctionSettlement.Epoch) (status : Nat)
    (answers : Agrees h (book (t id .side) (t id .limit) e.tick)
      (comparison (t id .side) (t id .limit) e.tick)) :
    ∃ a reuse log, Operation.submit a reuse ∈ ops ∧ a.id = id ∧ t id = a.row ∧
      invoke (load x.file) .crosses h =
        some (doneWith (flag a.bid (AuctionSettlement.Projection.crosses e (a.slot status))) log) ∧
      log.take 2 = [readSide,readLimit] := by
  obtain ⟨a,reuse,mem,same,eq⟩ := complete ok ran held
  rw [eq] at answers
  obtain ⟨log,done,lookups⟩ := CodeEpochCapacity.crossing ok e (a.slot status) answers
  exact ⟨a,reuse,log,mem,same,eq,done,lookups⟩

end SoraSwap.CodeEpochFields

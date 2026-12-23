/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientCleanup

/-!
One regular file, from fresh creation until its last reference disappears.
A handle identifies a principal and one live descriptor slot in its scope.
A successful data open requires a link and a read or write bit in the
applicable permission class. We overapproximate either right as both.
Either group choice is possible. Directory changes can add or remove
links without granting a descriptor. Already open handles survive chmod
and unlink. Model transfer, duplication and inheritance as copies.

Assume ordinary unprivileged access, no ACL grants or bypass of the
mode checks, and faithful reporting of descriptor transfers and changes
of identity. Metadata, lengths and the action schedule are observable.
-/
namespace SoraSwap.FileCustody

abbrev Bytes := List UInt8

structure Handle where
  uid : Nat
  slot : Nat
  deriving DecidableEq

structure Control where
  mode : Nat
  links : Nat
  handles : List Handle
  deriving DecidableEq

structure File where
  control : Control
  data : Bytes
  deriving DecidableEq

inductive Action where
  | chmod (actor mode : Nat)
  | link
  | unlink
  | acquire (dest : Handle) (group : Bool)
  | copy (src dest : Handle)
  | close (h : Handle)
  | read (h : Handle) (start count : Nat)
  | append (h : Handle) (data : Bytes)
  deriving DecidableEq

def rights (mode shift : Nat) : Nat := (mode / shift % 8) / 2

def privateMode (mode : Nat) : Prop := rights mode 8 = 0 ∧ rights mode 1 = 0

def allowed (owner : Nat) (c : Control) (h : Handle) (group : Bool) : Bool :=
  decide (0 < c.links ∧ rights c.mode (if h.uid = owner then 64 else if group then 8 else 1) ≠ 0)

def Control.advance (owner : Nat) (c : Control) : Action → Control
  | .chmod actor mode => if actor = owner then {c with mode} else c
  | .link => if c.links = 0 ∧ c.handles = [] then c else {c with links := c.links + 1}
  | .unlink => {c with links := c.links - 1}
  | .acquire h group => if allowed owner c h group then {c with handles := h :: c.handles} else c
  | .copy h dest => if h ∈ c.handles then {c with handles := dest :: c.handles} else c
  | .close h => {c with handles := c.handles.filter (· != h)}
  | .read .. | .append .. => c

def step (owner : Nat) (s : File) (e : Action) : File :=
  ⟨s.control.advance owner e,match e with
    | .append h bytes => if h ∈ s.control.handles then s.data ++ bytes else s.data
    | _ => s.data⟩

def run (owner : Nat) (s : File) (xs : List Action) := xs.foldl (step owner) s

def Guard (owner : Nat) : Action → Prop
  | .chmod actor mode => actor = owner → privateMode mode
  | .copy h dest => h.uid = owner → dest.uid = owner
  | _ => True

def Safe (owner : Nat) (xs : List Action) := ∀ e ∈ xs, Guard owner e

def Private (owner : Nat) (s : File) :=
  privateMode s.control.mode ∧ ∀ h ∈ s.control.handles, h.uid = owner

def fresh (owner fd links : Nat) : File := ⟨⟨384,links,[⟨owner,fd⟩]⟩,[]⟩

def read (s : File) (h : Handle) (start count : Nat) : Option Bytes :=
  if h ∈ s.control.handles then some ((s.data.drop start).take count) else none

variable {owner fd links : Nat} {s t : File} {e : Action} {h : Handle}
  {xs ys l r : List Action}

theorem created : Private owner (fresh owner fd links) := by
  refine ⟨?_,?_⟩
  · change rights 384 8 = 0 ∧ rights 384 1 = 0
    decide +kernel
  simp [fresh]

theorem denied (p : Private owner s) (other : h.uid ≠ owner) (group : Bool) :
    allowed owner s.control h group = false := by
  cases group <;> simp [allowed,other,p.1.1,p.1.2]

theorem Private.advance (p : Private owner s) (ok : Guard owner e) :
    Private owner (step owner s e) := by
  change privateMode (s.control.advance owner e).mode ∧
    ∀ h ∈ (s.control.advance owner e).handles, h.uid = owner
  cases e with
  | chmod actor mode =>
    by_cases eq : actor = owner
    · simpa only [Control.advance,eq,↓reduceIte] using And.intro (ok eq) p.2
    · simpa only [Control.advance,ite_eq_right eq] using And.intro p.1 p.2
  | acquire h group =>
    simp only [Control.advance]
    split
    · rename_i yes
      exact ⟨p.1,List.forall_mem_cons.mpr ⟨Classical.byContradiction
        (fun other => Bool.noConfusion (yes.symm.trans (denied p other group))),p.2⟩⟩
    · exact p
  | copy h dest =>
    simp only [Control.advance]
    split
    · rename_i held
      exact ⟨p.1,List.forall_mem_cons.mpr ⟨ok (p.2 _ held),p.2⟩⟩
    · exact p
  | close h => exact ⟨p.1,fun y mem => p.2 y (List.mem_filter.mp mem).1⟩
  | link => simp only [Control.advance]; split <;> exact ⟨p.1,p.2⟩
  | _ => exact ⟨p.1,p.2⟩

theorem Private.history (p : Private owner s) (ok : Safe owner xs) :
    Private owner (run owner s xs) := by
  induction xs generalizing s with
  | nil => exact p
  | cons e rest ih =>
    exact ih (p.advance (ok e List.mem_cons_self)) (fun y mem => ok y (List.mem_cons_of_mem _ mem))

theorem Safe.append : Safe owner (l ++ r) ↔ Safe owner l ∧ Safe owner r := by
  simp only [Safe,List.forall_mem_append]

theorem run_append (owner : Nat) (s : File) (l r : List Action) :
    run owner s (l ++ r) = run owner (run owner s l) r :=
  List.foldl_append

theorem Private.foreign (p : Private owner s) (other : h.uid ≠ owner) :
    h ∉ s.control.handles ∧ (∀ i n, read s h i n = none) ∧
    (∀ bytes, step owner s (.append h bytes) = s) ∧
    ∀ group, step owner s (.acquire h group) = s := by
  have miss : h ∉ s.control.handles := fun mem => other (p.2 h mem)
  exact ⟨miss,by simp [read,miss],by simp [step,Control.advance,miss],
    by simp [step,Control.advance,denied p other]⟩

theorem every_cut (p : Private owner s) (ok : Safe owner xs) (cut : xs = l ++ r)
    (other : h.uid ≠ owner) :
    let now := run owner s l
    (∀ i n, read now h i n = none) ∧ (∀ bytes, step owner now (.append h bytes) = now) ∧
    ∀ group, step owner now (.acquire h group) = now := by
  subst xs
  exact ((p.history (Safe.append.mp ok).1).foreign other).2

/-- A read by another user requires a specific earlier relaxation of
    permissions or a copy across user identities in this model. -/
theorem disclosure {val : Bytes} {i n : Nat} (p : Private owner s)
    (other : h.uid ≠ owner) (leaked : read (run owner s xs) h i n = some val) :
    (∃ mode, Action.chmod owner mode ∈ xs ∧ ¬ privateMode mode) ∨
    ∃ a b, Action.copy a b ∈ xs ∧ a.uid = owner ∧ b.uid ≠ owner := by
  apply Classical.byContradiction
  intro fail
  have guarded : Safe owner xs := by
    intro e hit
    cases e with
    | chmod who mode =>
      rintro rfl
      exact Classical.byContradiction fun bad => fail (.inl ⟨_,hit,bad⟩)
    | copy a b =>
      intro same
      exact Classical.byContradiction fun bad => fail (.inr ⟨_,_,hit,same,bad⟩)
    | _ => trivial
  have impossible := ((p.history guarded).foreign other).2.1 i n
  rw [impossible] at leaked
  contradiction

/-- The observer sees each permission change, attachment, I/O size
    and descriptor identity. Owner read data stays local. -/
def outline : Action → Action
  | .append h bytes => .append h (List.replicate bytes.length 0)
  | e => e

def visible (owner : Nat) (s : File) : Action → Option Bytes
  | .read h i n => if h.uid = owner then none else read s h i n
  | _ => none

def metadata (s : File) := (s.control,s.data.length)

def observe (owner : Nat) (s : File) : List Action →
    List (Action × Option Bytes × Control × Nat)
  | [] => []
  | e :: rest =>
    let next := step owner s e
    (outline e,visible owner s e,metadata next) :: observe owner next rest

theorem Private.hidden (p : Private owner s) (e : Action) : visible owner s e = none := by
  cases e with
  | read h i n =>
    by_cases same : h.uid = owner
    · simp [visible,same]
    · simp [visible,same,(p.foreign same).2.1]
  | _ => rfl

theorem same_step {f : Action} (owner : Nat) (before : metadata s = metadata t)
    (plan : outline e = outline f) : metadata (step owner s e) = metadata (step owner t f) := by
  obtain ⟨control,size⟩ := Prod.mk.inj before
  cases e <;> cases f <;> simp only [outline,reduceCtorEq] at plan
  all_goals try (cases plan; simp [step,Control.advance,metadata,control,size]; done)
  obtain ⟨rfl,equal⟩ := Action.append.inj plan
  have lengths := congrArg List.length equal
  simp only [List.length_replicate] at lengths
  simp only [step,Control.advance,metadata,control]
  split <;> simp [size,lengths]

theorem independent (left : Private owner s) (right : Private owner t)
    (a : Safe owner xs) (b : Safe owner ys) (before : metadata s = metadata t)
    (plan : xs.map outline = ys.map outline) :
    observe owner s xs = observe owner t ys ∧
    metadata (run owner s xs) = metadata (run owner t ys) := by
  induction xs generalizing s t ys with
  | nil => cases ys <;> simp_all [observe,run]
  | cons e tail ih =>
    cases ys with
    | nil => contradiction
    | cons f rest =>
      obtain ⟨one,more⟩ := List.cons.inj plan
      have now := same_step owner before one
      obtain ⟨next,last⟩ := ih (left.advance (a _ List.mem_cons_self))
        (right.advance (b _ List.mem_cons_self)) (fun _ hit => a _ (List.mem_cons_of_mem _ hit))
        (fun _ hit => b _ (List.mem_cons_of_mem _ hit)) now more
      exact ⟨by rw [observe,observe,left.hidden,right.hidden,one,now,next],last⟩

/-- This single-object model tracks references, with no byte erasure claim.
    A fresh allocation reusing an inode would constitute a different object. -/
def Gone (s : File) := s.control.links = 0 ∧ s.control.handles = []

theorem Gone.step (old : Gone s) (owner : Nat) (e : Action) :
    Gone (FileCustody.step owner s e) ∧ (FileCustody.step owner s e).data = s.data := by
  obtain ⟨links,handles⟩ := old
  cases e <;> simp [Gone,FileCustody.step,Control.advance,allowed,links,handles]
  split <;> simp [links,handles]

theorem Gone.later (old : Gone s) (owner : Nat) (xs : List Action) :
    Gone (run owner s xs) ∧ (run owner s xs).data = s.data ∧
    ∀ h i n, read (run owner s xs) h i n = none := by
  induction xs generalizing s with
  | nil => exact ⟨old,rfl,by simp [run,read,old.2]⟩
  | cons e rest ih =>
    obtain ⟨next,same⟩ := old.step owner e
    obtain ⟨gone,kept,denied⟩ := ih next
    exact ⟨gone,kept.trans same,denied⟩

end SoraSwap.FileCustody

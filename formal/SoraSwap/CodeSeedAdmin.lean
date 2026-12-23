/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedDecode
import SoraSwap.SeedPosted

/-!
The executor stores one immutable configuration, two flags and five
accounting values. The deploying host supplies a fresh instance, the
authority and the contract subject. For subsequent management calls the
host supplies admission, JSON field lookup, the nested account response
and atomic acceptance of the proposed change.
-/
namespace SoraSwap.CodeSeedAdmin
open CodeImage (File)
open CodePolicy (Loaded)
open CodeSeedMachine (Cell Event Result Path)
open CodeSeedGuards (Input inspect select actual)
open CodeSeedSpec (spec)
open CodeSeedDecode (decode decoded effects shape)

structure Config (n : Nat) where
  owner : Fin n
  guardian : Fin n
  executor : Fin n
  factory : Fin n
  pool : List UInt8
  base : Ledger.Asset
  quote : Ledger.Asset
  deriving DecidableEq, Repr

structure Store (n : Nat) where
  config : Config n
  initialized : Bool
  paused : Bool
  totals : SeedPosted.Counters
  slot : Nat

variable {n : Nat} {x : Loaded} {c : Config n}

def Separated (c : Config n) :=
  c.base ≠ c.quote ∧ c.executor ≠ c.owner ∧ c.factory ≠ c.owner ∧
  c.factory ≠ c.executor ∧ c.guardian ≠ c.owner ∧ c.guardian ≠ c.executor ∧
  c.guardian ≠ c.factory

instance (c : Config n) : Decidable (Separated c) := by unfold Separated; infer_instance

def initial (c : Config n) : Store n := ⟨c,true,true,⟨0,0,0,0⟩,0⟩

inductive Value (n : Nat) where
  | bytes (raw : List UInt8)
  | asset (id : Ledger.Asset)
  | account (who : Fin n)
  | integer (v : Nat)
  | quantity (v : Nat)
  deriving DecidableEq, Repr

abbrev Assignment (n : Nat) := Nat × Nat × Value n

def storage (s : Store n) : List (Assignment n) :=
  [(16,13,.integer s.initialized.toNat),(0,1,.account s.config.owner),
   (9,1,.account s.config.guardian),(12,13,.integer s.paused.toNat),
   (4,5,.bytes s.config.pool),(6,7,.asset s.config.base),(8,7,.asset s.config.quote),
   (10,1,.account s.config.executor),(11,1,.account s.config.factory),
   (18,13,.integer s.totals.count),(21,20,.quantity s.totals.base),
   (22,20,.quantity s.totals.quote),(23,20,.quantity s.totals.shares),(24,13,.integer s.slot)]

theorem layout (s : Store n) :
    (storage s).map (fun a => (a.1,a.2.1)) =
      (CodeSeedABI.fields.map (fun f => (f.index,f.schema))).insertIdx 4 (4,5) ∧
    ((storage s).map Prod.fst).Nodup ∧ (storage s).length = 14 := by
  refine ⟨rfl,?_,rfl⟩
  change List.Nodup [16,0,9,12,4,6,8,10,11,18,21,22,23,24]
  decide

def init (c : Config n) : Input where
  method := .root .initSeed
  test
    | 156 => decide (c.base = c.quote)
    | 174 => decide (c.executor = c.owner)
    | 347 => decide (c.factory = c.owner)
    | 357 => decide (c.factory = c.executor)
    | 369 => decide (c.guardian = c.owner)
    | 379 => decide (c.guardian = c.executor)
    | 389 => decide (c.guardian = c.factory)
    | _ => false

theorem valid (c : Config n) : select (init c) = .initSeed .valid ↔ Separated c := by
  simp [select,init,CodeSeedGuards.init,Separated]
  repeat' split
  all_goals simp_all

def resolve (c : Config n) : Cell → Option (Value n)
  | .authority => some (.account c.owner)
  | .subject => some (.account c.executor)
  | .guardian => some (.account c.guardian)
  | .factory => some (.account c.factory)
  | .pool => some (.bytes c.pool)
  | .baseAsset => some (.asset c.base)
  | .quoteAsset => some (.asset c.quote)
  | .lit 15 => some (.integer 1)
  | .lit 17 => some (.integer 0)
  | .lit 19 => some (.quantity 0)
  | _ => none

def assign (c : Config n) : Event → Option (Assignment n)
  | .write k (.encoded tag v) => do return (k,tag,← resolve c v)
  | _ => none

def writes (file : File) (c : Config n) : Option (List (Assignment n)) := do
  let .boot ← decode file (init c) | none
  (shape .boot).log.mapM (assign c)

def bit : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

def unpack : List (Assignment n) → Option (Store n)
  | [(16,13,.integer a),(0,1,.account o),(9,1,.account g),(12,13,.integer p),
     (4,5,.bytes pool),(6,7,.asset b),(8,7,.asset q),(10,1,.account e),(11,1,.account f),
     (18,13,.integer count),(21,20,.quantity base),(22,20,.quantity quote),
     (23,20,.quantity shares),(24,13,.integer slot)] => do
       return ⟨⟨o,g,e,f,pool,b,q⟩,← bit a,← bit p,⟨count,base,quote,shares⟩,slot⟩
  | _ => none

theorem roundtrip (s : Store n) : unpack (storage s) = some s := by
  obtain ⟨_,a,p,_,_⟩ := s
  cases a <;> cases p <;> rfl

def deploy (file : File) (c : Config n) (prior : Option (Store n)) :=
  match prior with
  | some _ => none
  | none => (writes file c).bind unpack

theorem ordered (ok : CodeSeedImage.Checked x) (h : Separated c) :
    ∃ r, inspect x.file (init c) = some r ∧ r.final = .returned [.raw 0] ∧
      (effects r).log.mapM (assign c) = some (storage (initial c)) ∧
      writes x.file c = some (storage (initial c)) := by
  rw [actual ok,writes,decoded ok,(valid c).2 h]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem rejected (ok : CodeSeedImage.Checked x) (h : ¬ Separated c) :
    ∃ r, inspect x.file (init c) = some r ∧
      r.final = .aborted 2 (if c.base = c.quote then 1 else 2) ∧
      (effects r).log = [] ∧ writes x.file c = none := by
  rw [actual ok,writes,decoded ok]
  refine ⟨_,rfl,?_⟩
  simp only [select,init,CodeSeedGuards.init,decide_eq_true_eq]
  repeat' split
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | (exfalso; apply h; unfold Separated; solve_by_elim (maxDepth := 14) [And.intro])

theorem fresh (ok : CodeSeedImage.Checked x) (c : Config n) (prior : Option (Store n)) :
    deploy x.file c prior = if prior.isNone ∧ Separated c then some (initial c) else none := by
  cases prior with
  | some _ => simp [deploy]
  | none =>
    by_cases h : Separated c
    · obtain ⟨_,_,_,_,yes⟩ := ordered ok h
      simp [deploy,yes,h,roundtrip]
    · obtain ⟨_,_,_,_,no⟩ := rejected ok h
      simp [deploy,no,h]

variable {α : Type}

structure Host (n : Nat) (α : Type) where
  actor : Fin n
  admin : Bool
  name : α → Option String
  account : List UInt8 → Option (Fin n)

inductive Request (α : Type) where
  | pause (z : Int)
  | permission (payload : α) (enabled : Bool)
  deriving DecidableEq, Repr

def gate (s : Store n) (actor : Fin n) : Input where
  method := .ownerCheck
  test := fun pc => pc == 19 && decide (actor = s.config.owner)

def input (s : Store n) (h : Host n α) : Request α → Input
  | .pause z => {
      method := .root .pause
      test := fun pc => match pc with
        | 918 => decide (z = 0)
        | 974 => decide (z = 1)
        | 947 => decide (h.actor = s.config.owner)
        | 990 => decide (h.actor = s.config.guardian)
        | _ => false }
  | .permission p enabled => {
      method := .root .permission
      flag := enabled
      test := fun pc => match pc with
        | 834 => (h.name p).isSome
        | 846 => decide (h.name p = some "CanTransferAsset")
        | _ => false }

/-- Execute the first internal owner call in its own interpreted frame.
An abort discards the entire caller continuation, including any speculative
JSON lookup and any proposed write or permission change. -/
def before : Event → Bool
  | .call .. => false
  | _ => true

def attach (child : Option Result) (r : Result) : Option Result := do
  let past := r.log.takeWhile before
  match r.log.dropWhile before with
  | [] => return r
  | e@(.call _ .ownerCheck []) :: rest =>
    let checked ← child
    let joined := past ++ (e :: checked.log)
    match checked.final with
    | .aborted t code => return ⟨.aborted t code,joined⟩
    | .returned [.raw 0] => return ⟨r.final,joined ++ rest⟩
    | _ => none
  | _ => none

def execute (file : File) (s : Store n) (h : Host n α) (q : Request α) :=
  (inspect file (input s h q)).bind (attach (inspect file (gate s h.actor)))

theorem frames (ok : CodeSeedImage.Checked x) (s : Store n) (h : Host n α) (q : Request α) :
    execute x.file s h q =
      attach (some (spec (.ownerCheck (decide (h.actor = s.config.owner)))))
        (spec (select (input s h q))) := by
  rw [execute,actual ok,actual ok]
  rfl

theorem refused (ok : CodeSeedImage.Checked x) (s : Store n) (h : Host n α)
    (other : h.actor ≠ s.config.owner) (p : α) (b : Bool) :
    let r := spec (.ownerCheck false)
    execute x.file s h (.permission p b) =
      some ⟨.aborted 2 3,.call 826 .ownerCheck [] :: r.log⟩ ∧
    execute x.file s h (.pause 0) =
      some ⟨.aborted 2 3,[.test 918 0x1010a .paused (.lit 17),
        .test 931 0x1010a .paused (.lit 15),.call 1004 .ownerCheck []] ++ r.log⟩ := by
  dsimp only
  rw [frames ok,frames ok,decide_eq_false other]
  constructor
  · simp only [select,input]
    split
    · cases decide (h.name p = some "CanTransferAsset") <;> rfl
    · rfl
  · rfl

/-- The JSON is already visible to the host before the name check.
After an owner check succeeds the caller discloses this same prefix
even for missing and disallowed names. -/
theorem disclosed (ok : CodeSeedImage.Checked x) (s : Store n) (h : Host n α)
    (own : h.actor = s.config.owner) (p : α) (b : Bool) :
    ∃ stop tail, execute x.file s h (.permission p b) =
      some ⟨stop,[.call 826 .ownerCheck []] ++ (spec (.ownerCheck true)).log ++
        [.publish .json,.publish (.lit 31),.readName .json (.lit 31)] ++ tail⟩ := by
  rw [frames ok,decide_eq_true own]
  simp only [select,input]
  split
  · cases decide (h.name p = some "CanTransferAsset") <;> exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩

inductive Outcome (n : Nat) (α : Type) where
  | denied
  | aborted (code : Nat)
  | unavailable (pool : List UInt8)
  | set (paused : Bool)
  | change (pool : List UInt8) (who : Fin n) (payload : α) (enabled : Bool)
  deriving DecidableEq, Repr

def proposal (s : Store n) (h : Host n α) (p : α) (enabled : Bool) : Outcome n α :=
  match h.account s.config.pool with
  | none => .unavailable s.config.pool
  | some id => .change s.config.pool id p enabled

/-- Only the pool lookup at site 867 can supply the account operand.
The exact payload goes to the host, including fields opaque to this model. -/
def interpret (s : Store n) (h : Host n α) (q : Request α) (r : Result) : Option (Outcome n α) :=
  match effects r,q with
  | ⟨.aborted 2 code,_⟩,_ => some (.aborted code)
  | ⟨.returned [.raw 0],[.call 1004 .ownerCheck [],.write 12 (.encoded 13 .paused)]⟩,.pause 0 =>
    some (.set false)
  | ⟨.returned [.raw 0],[.write 12 (.encoded 13 .paused)]⟩,.pause 1 => some (.set true)
  | ⟨.returned [.raw 0],[.call 826 .ownerCheck [],.readName .json (.lit 31),
      .nested 867 (.field 4) (.lit 33) [] 80,.permission 879 0x34 (.out 867) .json]⟩,
      .permission p _ => some (proposal s h p true)
  | ⟨.returned [.raw 0],[.call 826 .ownerCheck [],.readName .json (.lit 31),
      .nested 867 (.field 4) (.lit 33) [] 80,.permission 905 0x35 (.out 867) .json]⟩,
      .permission p _ => some (proposal s h p false)
  | _,_ => none

def run (file : File) (s : Store n) (h : Host n α) (q : Request α) : Option (Outcome n α) :=
  if h.admin then (execute file s h q).bind (interpret s h q)
  else some .denied

def expected (s : Store n) (h : Host n α) (q : Request α) : Outcome n α :=
  if h.admin then
    match q with
    | .pause z =>
      if z = 0 then
        if h.actor = s.config.owner then .set false else .aborted 3
      else if z = 1 then
        if h.actor = s.config.owner ∨ h.actor = s.config.guardian then .set true else .aborted 4
      else .aborted 6
    | .permission p b =>
      if h.actor ≠ s.config.owner then .aborted 3
      else if h.name p ≠ some "CanTransferAsset" then .aborted 10
      else proposal s h p b
  else .denied

theorem exactCall (ok : CodeSeedImage.Checked x) (s : Store n) (h : Host n α) (q : Request α) :
    run x.file s h q = some (expected s h q) := by
  rw [run,frames ok,expected.eq_def]
  split
  · cases q with
    | pause z =>
      simp only [select,input,CodeSeedGuards.pause,decide_eq_true_eq,Bool.not_eq_true',
        decide_eq_false_iff_not]
      by_cases zero : z = 0
      · subst z
        by_cases own : h.actor = s.config.owner <;> simp only [own,decide_true,decide_false,
          ite_true,ite_false] <;> rfl
      by_cases one : z = 1
      · subst z
        by_cases own : h.actor = s.config.owner
        · simp only [zero,own,decide_true,ite_true,ite_false,true_or]; rfl
        simp only [zero,own,decide_false,ite_false,false_or]
        by_cases g : h.actor = s.config.guardian <;> simp only [g,ite_true,ite_false] <;> rfl
      simp only [zero,one,not_false_eq_true,ite_true,ite_false]
      rfl
    | permission p b =>
      simp only [select,input]
      by_cases own : h.actor = s.config.owner
      · simp only [own,ne_eq,not_true_eq_false,ite_false,decide_true]
        cases field : h.name p with
        | none => rfl
        | some k =>
          by_cases good : k = "CanTransferAsset" <;> cases b <;>
            simp only [Option.isSome_some,ite_true,Option.some.injEq,good,decide_true,
              decide_false,not_false_eq_true,not_true_eq_false,ite_false] <;> rfl
      · simp only [own]
        split
        · cases decide (h.name p = some "CanTransferAsset") <;> rfl
        · rfl
  · rfl

def CanSet (s : Store n) (h : Host n α) (z : Int) :=
  h.admin = true ∧ ((z = 0 ∧ h.actor = s.config.owner) ∨
    (z = 1 ∧ (h.actor = s.config.owner ∨ h.actor = s.config.guardian)))

def CanChange (s : Store n) (h : Host n α) (p : α) (who : Fin n) :=
  h.admin = true ∧ h.actor = s.config.owner ∧ h.name p = some "CanTransferAsset" ∧
    h.account s.config.pool = some who

instance (s : Store n) (h : Host n α) (z : Int) : Decidable (CanSet s h z) := by
  unfold CanSet; infer_instance

instance (s : Store n) (h : Host n α) (p : α) (who : Fin n) :
    Decidable (CanChange s h p who) := by unfold CanChange; infer_instance

theorem pause_iff (ok : CodeSeedImage.Checked x) (s : Store n) (h : Host n α)
    (z : Int) (b : Bool) :
    run x.file s h (.pause z) = some (.set b) ↔ CanSet s h z ∧ b = decide (z = 1) := by
  rw [exactCall ok]
  by_cases one : z = 1 <;> simp only [expected,CanSet,Option.some.injEq,one,decide_true,decide_false]
  all_goals grind

theorem change_iff (ok : CodeSeedImage.Checked x) (s : Store n) (h : Host n α)
    (p body : α) (b enabled : Bool) (who : Fin n) (pool : List UInt8) :
    run x.file s h (.permission p b) = some (.change pool who body enabled) ↔
      CanChange s h p who ∧ pool = s.config.pool ∧ body = p ∧ enabled = b := by
  rw [exactCall ok]
  simp only [expected,CanChange,proposal,Option.some.injEq]
  repeat' split
  all_goals grind

structure Book (n : Nat) (α : Type) where
  store : Store n
  granted : Fin n → α → Bool

structure Call (n : Nat) (α : Type) where
  host : Host n α
  request : Request α
  accepted : Bool

variable [DecidableEq α]

/-- Atomic commit is external. Permission storage is indexed by both
recipient and complete payload. In particular, the name guard alone does
not establish that a permission bucket belongs to the executor. -/
def commit (file : File) (a : Book n α) (r : Call n α) : Book n α :=
  if r.accepted then
    match run file a.store r.host r.request with
    | some (.set b) => {a with store := {a.store with paused := b}}
    | some (.change _ who p b) =>
      {a with granted := fun i v => if i = who ∧ v = p then b else a.granted i v}
    | _ => a
  else a

theorem pause (ok : CodeSeedImage.Checked x) (a : Book n α) (h : Host n α) (z : Int)
    (accepted : Bool) :
    commit x.file a ⟨h,.pause z,accepted⟩ =
      if accepted = true ∧ CanSet a.store h z then
        {a with store := {a.store with paused := decide (z = 1)}} else a := by
  have ran := exactCall ok a.store h (.pause z)
  simp only [expected] at ran
  repeat' split at ran
  all_goals simp only [commit,ran,CanSet]
  all_goals by_cases one : z = 1 <;> simp only [one,decide_true,decide_false] <;> grind

theorem permission (ok : CodeSeedImage.Checked x) (a : Book n α) (h : Host n α)
    (p : α) (b accepted : Bool) :
    let u := commit x.file a ⟨h,.permission p b,accepted⟩
    u.store = a.store ∧ ∀ who v, u.granted who v =
      if accepted = true ∧ CanChange a.store h p who ∧ v = p then b else a.granted who v := by
  have ran := exactCall ok a.store h (.permission p b)
  simp only [expected,proposal] at ran
  repeat' split at ran
  all_goals cases accepted <;> simp only [commit,ran,CanChange,Bool.false_eq_true,ite_false,ite_true]
  all_goals refine ⟨trivial,fun who v => ?_⟩
  all_goals grind

theorem immutable (file : File) (a : Book n α) (rs : List (Call n α)) :
    let s := (rs.foldl (commit file) a).store
    s.config = a.store.config ∧ s.initialized = a.store.initialized ∧
      s.totals = a.store.totals ∧ s.slot = a.store.slot := by
  induction rs generalizing a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    rw [List.foldl_cons]
    have step := ih (commit file a r)
    unfold commit at step ⊢
    split at step <;> try split at step
    all_goals simp_all

theorem locked (ok : CodeSeedImage.Checked x) (a : Book n α) (rs : List (Call n α))
    (initially : a.store.paused = true)
    (noResume : ∀ r ∈ rs, r.request = .pause 0 → r.accepted = true →
      r.host.admin = true → r.host.actor ≠ a.store.config.owner) :
    (rs.foldl (commit x.file) a).store.paused = true := by
  induction rs generalizing a with
  | nil => exact initially
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    · obtain ⟨h,q,accepted⟩ := r
      cases q with
      | permission p b => rw [(permission ok a h p b accepted).1,initially]
      | pause z =>
        rw [pause ok]
        split
        · rename_i acceptedCall
          rcases acceptedCall.2.2 with ⟨rfl,own⟩ | ⟨rfl,_⟩
          · exact (noResume _ List.mem_cons_self rfl acceptedCall.1 acceptedCall.2.1 own).elim
          · rfl
        · exact initially
    · have fixed := (immutable x.file a [r]).1
      rw [List.foldl_cons,List.foldl_nil] at fixed
      rw [fixed]
      exact fun y hy => noResume y (List.mem_cons_of_mem _ hy)

theorem protectedRight (ok : CodeSeedImage.Checked x) (a : Book n α) (rs : List (Call n α))
    (who : Fin n) (v : α)
    (unchanged : ∀ r ∈ rs, ∀ b, r.request = .permission v b → r.accepted = true →
      ¬ CanChange a.store r.host v who) :
    (rs.foldl (commit x.file) a).granted who v = a.granted who v := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    · obtain ⟨h,q,accepted⟩ := r
      cases q with
      | pause z => rw [pause ok]; split <;> rfl
      | permission p b =>
        rw [(permission ok a h p b accepted).2]
        split
        · rename_i yes
          obtain ⟨good,valid,rfl⟩ := yes
          exact (unchanged _ List.mem_cons_self b rfl good valid).elim
        · rfl
    · have fixed := (immutable x.file a [r]).1
      rw [List.foldl_cons,List.foldl_nil] at fixed
      unfold CanChange
      rw [fixed]
      exact fun y hy => unchanged y (List.mem_cons_of_mem _ hy)

end SoraSwap.CodeSeedAdmin

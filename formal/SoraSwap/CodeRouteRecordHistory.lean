/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteRecord

/-!
Interpret the extracted writes and event in order. A successful record
uses the initialized pre-call head and a natural-number model of exact
host arithmetic. Accounts are public identifiers, quantities are in
their respective atomic units, and the height comes from the block host.
The presence of a new map entry is observable even when its value is zero.
-/
namespace SoraSwap.CodeRouteRecord
open CodeImage (File)

structure Input where
  trader : Nat
  direction : Nat
  amountIn : Nat
  amountOut : Nat
  minOut : Nat
  height : Nat
  deriving DecidableEq, Repr

def Input.arguments (i : Input) := [i.trader,i.direction,i.amountIn,i.amountOut,i.minOut]

structure Cell where
  name : Nat
  index : Option Nat
  deriving DecidableEq, Repr

abbrev Store := Cell → Nat

def head : Cell := ⟨19,none⟩
def atID (name id : Nat) : Cell := ⟨name,some id⟩

inductive Action where
  | save (dst : Cell) (v : Nat)
  | emit (ordinal : Nat) (args : List Nat)
  deriving DecidableEq, Repr

/-- The checked trace reads only once, before any writes. -/
def value (s : Store) (i : Input) : Source → Option Nat
  | .arg n => i.arguments[n]?
  | .field k => some (s ⟨k,none⟩)
  | .increment k => some (s ⟨k,none⟩ + 1)
  | .height => some i.height

def cell (s : Store) (i : Input) (p : Path) : Option Cell := do
  match p.key with
  | none => return ⟨p.name,none⟩
  | some k => return atID p.name (← value s i k.value)

def interpret (s : Store) (i : Input) : List Effect → Option (List Action)
  | [] => some []
  | .save _ dst w :: rest => do
    return .save (← cell s i dst) (← value s i w.value) :: (← interpret s i rest)
  | .emit _ ordinal args :: rest => do
    return .emit ordinal (← args.mapM (value s i)) :: (← interpret s i rest)
  | _ :: rest => interpret s i rest

def run (f : File) (s : Store) (i : Input) := (extract f).bind (interpret s i)

def payload (s : Store) (i : Input) :=
  [s head + 1,i.amountIn,i.amountOut,i.minOut,i.direction]

def receipt (s : Store) (i : Input) : List Action :=
  let id := s head + 1
  [.save head id,
   .save (atID 21 id) i.trader,
   .save (atID 22 id) i.direction,
   .save (atID 23 id) i.amountIn,
   .save (atID 25 id) i.amountOut,
   .save (atID 26 id) i.minOut,
   .save (atID 27 id) i.height,
   .emit 0 (payload s i)]

def events (xs : List Action) := xs.filterMap fun a =>
  match a with
  | .save .. => none
  | .emit k args => some (k,args)

def writes (xs : List Action) : Cell → Option Nat :=
  xs.foldl (fun table a => match a with
    | .save dst v => fun c => if c = dst then some v else table c
    | .emit .. => table) (fun _ => none)

def applyWrites (s : Store) (xs : List Action) : Store := fun c => (writes xs c).getD (s c)

def commit (s : Store) (i : Input) := applyWrites s (receipt s i)

def row (s : Store) (id : Nat) : Input :=
  ⟨s (atID 21 id),s (atID 22 id),s (atID 23 id),s (atID 25 id),s (atID 26 id),s (atID 27 id)⟩

def changed (id : Nat) := head :: [21,22,23,25,26,27].map (fun k => atID k id)

structure Correct (f : File) (s : Store) (i : Input) : Prop where
  executed : run f s i = some (receipt s i)
  published : (run f s i).map events = some [(0,payload s i)]
  applied : (run f s i).map (applyWrites s) = some (commit s i)
  advanced : commit s i head = s head + 1
  inserted : ∀ c, (writes (receipt s i) c).isSome = true ↔ c ∈ changed (s head + 1)
  recorded : row (commit s i) (s head + 1) = i
  frame : ∀ c, c ∉ changed (s head + 1) → commit s i c = s c
  previous : ∀ id ≤ s head, row (commit s i) id = row s id

variable {f g : File}

theorem Checked.exact (ok : Checked f) (s : Store) (i : Input) :
    run f s i = some (receipt s i) := by
  rw [run,ok.trace]
  rfl

theorem advanced (s : Store) (i : Input) : commit s i head = s head + 1 := by
  rfl

theorem recorded (s : Store) (i : Input) : row (commit s i) (s head + 1) = i := by
  simp [row,commit,applyWrites,writes,receipt,head,atID]

theorem inserted (s : Store) (i : Input) (c : Cell) :
    (writes (receipt s i) c).isSome = true ↔ c ∈ changed (s head + 1) := by
  simp [writes,receipt,changed]
  grind

theorem frame (s : Store) (i : Input) (c : Cell) (away : c ∉ changed (s head + 1)) :
    commit s i c = s c := by
  have empty := mt (inserted s i c).mp away
  simp [commit,applyWrites,show writes (receipt s i) c = none from by simpa using empty]

theorem previous (s : Store) (i : Input) (id : Nat) (h : id ≤ s head) :
    row (commit s i) id = row s id := by
  have away (k : Nat) : atID k id ∉ changed (s head + 1) := by
    have old : id ≠ s head + 1 := by omega
    unfold head at old
    simp [atID,changed,head,old]
  unfold row
  simp only [fun k => frame s i _ (away k)]

theorem Checked.correct (ok : Checked f) (s : Store) (i : Input) : Correct f s i := by
  refine ⟨ok.exact s i,?_,?_,advanced s i,inserted s i,recorded s i,frame s i,previous s i⟩
  · rw [ok.exact]; rfl
  · rw [ok.exact]; rfl

/-- Serial successful calls, each reading the head updated by its predecessor. -/
def replay (f : File) (s : Store) : List Input → Option (Store × List (List Action))
  | [] => some (s,[])
  | i::rest => do
    let xs ← run f s i
    let (after,log) ← replay f (applyWrites s xs) rest
    return (after,xs::log)

def receipts (s : Store) : List Input → List (List Action)
  | [] => []
  | i::rest => receipt s i :: receipts (commit s i) rest

theorem Checked.replay (ok : Checked f) (s : Store) (xs : List Input) :
    replay f s xs = some (xs.foldl commit s,receipts s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [CodeRouteRecord.replay,ok.exact]
    simp only [Option.bind_eq_bind,Option.bind_some,ih]
    rfl

theorem serial_head (s : Store) (xs : List Input) :
    xs.foldl commit s head = s head + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons,ih,advanced,List.length_cons]
    omega

theorem serial_prior (s : Store) (xs : List Input) (id : Nat) (h : id ≤ s head) :
    row (xs.foldl commit s) id = row s id := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons,ih _ (by rw [advanced]; omega),previous _ _ _ h]

/-- Every record is still present at its exact ordinal after any suffix. -/
theorem Checked.retained (ok : Checked f) (s : Store) (before after : List Input) (i : Input) :
    (CodeRouteRecord.replay f s (before ++ i :: after)).map (fun out => row out.1 (s head + before.length + 1)) =
      some i := by
  rw [ok.replay,List.foldl_append,List.foldl_cons,← serial_head s before]
  simp only [Option.map_some]
  rw [serial_prior _ _ _ (by rw [advanced]; exact Nat.le_refl _),recorded]

/-- Event arguments omit trader and height. The contract's public storage
    writes disclose both. No statement is made about outer transaction
    metadata, the block itself, side channels or failed calls. -/
def publicFields (i : Input) := [i.amountIn,i.amountOut,i.minOut,i.direction]

theorem fullDisclosure (s t : Store) (i j : Input) :
    receipt s i = receipt t j ↔ s head = t head ∧ i = j := by
  cases i
  cases j
  simp [receipt,payload,atID]
  grind

theorem eventDisclosure (s t : Store) (i j : Input) :
    events (receipt s i) = events (receipt t j) ↔
      s head = t head ∧ publicFields i = publicFields j := by
  simp [receipt,events,payload,publicFields]

theorem logDisclosure (s t : Store) (xs ys : List Input) :
    receipts s xs = receipts t ys ↔ xs = ys ∧ (xs ≠ [] → s head = t head) := by
  induction xs generalizing s t ys with
  | nil => cases ys <;> simp [receipts]
  | cons i rest ih =>
    cases ys with
    | nil => simp [receipts]
    | cons j more =>
      simp only [receipts,List.cons.injEq,fullDisclosure,ih,advanced,Nat.add_right_cancel_iff]
      grind

theorem payloadDisclosure (s t : Store) (xs ys : List Input) :
    (receipts s xs).map events = (receipts t ys).map events ↔
      xs.map publicFields = ys.map publicFields ∧ (xs ≠ [] → s head = t head) := by
  induction xs generalizing s t ys with
  | nil => cases ys <;> simp [receipts]
  | cons i rest ih =>
    cases ys with
    | nil => simp [receipts]
    | cons j more =>
      simp only [receipts,List.map_cons,List.cons.injEq,eventDisclosure,ih,advanced,
        Nat.add_right_cancel_iff]
      grind

def observe (f : File) (s : Store) (xs : List Input) := (replay f s xs).map Prod.snd

theorem Checked.disclosure (ok : Checked f) (other : Checked g) (s t : Store) (xs ys : List Input) :
    observe f s xs = observe g t ys ↔ xs = ys ∧ (xs ≠ [] → s head = t head) := by
  simp only [observe,ok.replay,other.replay,Option.map_some,Option.some.injEq,logDisclosure]

theorem Checked.payloads (ok : Checked f) (other : Checked g) (s t : Store) (xs ys : List Input) :
    (observe f s xs).map (List.map events) = (observe g t ys).map (List.map events) ↔
      xs.map publicFields = ys.map publicFields ∧ (xs ≠ [] → s head = t head) := by
  simp only [observe,ok.replay,other.replay,Option.map_some,Option.some.injEq,payloadDisclosure]

theorem Checked.independent (ok : Checked f) (state : Privacy.Secrets → Store)
    (calls : Privacy.Secrets → List Input) :
    (∀ a b, observe f (state a) (calls a) = observe f (state b) (calls b)) ↔
    (∀ a b, calls a = calls b ∧ (calls a ≠ [] → state a head = state b head)) := by
  simp only [ok.disclosure ok]

theorem Checked.eventIndependent (ok : Checked f) (state : Privacy.Secrets → Store)
    (calls : Privacy.Secrets → List Input) :
    (∀ a b, (observe f (state a) (calls a)).map (List.map events) =
      (observe f (state b) (calls b)).map (List.map events)) ↔
    (∀ a b, (calls a).map publicFields = (calls b).map publicFields ∧
      (calls a ≠ [] → state a head = state b head)) := by
  simp only [ok.payloads ok]

end SoraSwap.CodeRouteRecord

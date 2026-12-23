/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageState
import SoraSwap.ProductControl
import SoraSwap.ControlOrder

/-!
Construct both the image comparison's tick witness and all external
amount controls from one replay of the same window. The interval input
has no external control callback. Reinstalling readers preserves the
entire replay, including its errors, by storage independence.
-/
namespace SoraSwap.NativeControl
open SignerTimeline (Population)
open NativeSeries (Block steps)
open MultiSigner (ledger)
open NativeContinuity (Window)
open NativeStateEvidence (Interval policy install tape)
open NativeImageState (blocks route owners)
open PaymentControl (Program Row read make Certified)
open PostedHistory (Policy posted)
open StateCell (Codec)
open ImageEvidence (Snapshot)

variable {n : Nat} {p : Population}

structure Input (p : Population) (n : Nat) where
  original : Block p n
  frames : List StateReading.Frame

def program (d : Policy n) : Window n → Program n
  | .perps c u _ _ => ProductControl.perps d c u
  | .twamm c u _ _ => ProductControl.twamm d c u
  | .sales c u _ _ => ProductControl.sales d c u
  | .escrow c u _ _ => ProductControl.escrow d c u
  | _ => ProductControl.plain d

theorem stable (d : Policy n) (st : AssetInstruction.Instances n) (w : Window n) :
    program {d with resolve := {d.resolve with storage := st}} w = program d w := by
  cases w <;> simp only [program,ProductControl.perps,ProductControl.twamm,ProductControl.sales,
    ProductControl.escrow,ProductControl.plain,ControlResolution.lookup,ControlResolution.perps,
    ControlResolution.twamm,ControlResolution.sale,ControlResolution.escrow]

theorem approvals (d : Policy n) (w : Window n) :
    (program d w).lookup = PostedHistory.lookup d := by
  cases w <;> rfl

def replay (s : Ledger.State n) (b : Block p n) :=
  make (program (policy s b) b.scope.window) (posted s b.steps)

def ticks : NativeImageSeries.Ticks p n := fun s b =>
  PaymentControl.ticks ((replay s b).getD [])

def fill (s : Ledger.State n) (i : Input p n) : Interval p n :=
  ⟨i.original,read ((replay s i.original).getD []),i.frames⟩

def prepare : Ledger.State n → List (Input p n) → List (Interval p n)
  | _,[] => []
  | s,i :: more => fill s i :: prepare (ledger s i.original.steps) more

theorem originals (s : Ledger.State n) (ins : List (Input p n)) :
    (prepare s ins).map Interval.original = ins.map Input.original := by
  induction ins generalizing s with
  | nil => rfl
  | cons i more ih => simp only [prepare,List.map_cons,ih]; rfl

theorem frames (s : Ledger.State n) (ins : List (Input p n)) :
    tape (prepare s ins) = ins.flatMap Input.frames := by
  unfold tape
  induction ins generalizing s with
  | nil => rfl
  | cons i more ih => simp only [prepare,List.flatMap_cons,ih]; rfl

def guardBlock (s : Ledger.State n) (b : Block p n) :=
  match replay s b with
  | none => false
  | some rows => ControlOrder.check b.scope.resolve rows

def check : Ledger.State n → List (Block p n) → Bool
  | _,[] => true
  | s,b :: more => guardBlock s b && check (ledger s b.steps) more

variable {s : Ledger.State n} {ins : List (Input p n)} {b : Block p n}
  {bs prior later : List (Block p n)} {c : Codec} {ps : List StatePoint.Proof} {x : Snapshot}

def Installed (s : Ledger.State n) (b : Block p n) :=
  ∀ t addr label i, StateReading.external label = true →
    b.scope.resolve.storage.observed t addr label i =
      if t.address = addr then read ((replay s b).getD []) t label i else none

def assemble (x : Snapshot) (c : Codec) (ps : List StatePoint.Proof)
    (es : List StateJournal.Event) (i : Interval p n) :=
  install c (NativeStateCatalog.set c (owners x) ps es (route x i))

theorem installed (s : Ledger.State n) (x : Snapshot) (c : Codec) (ps : List StatePoint.Proof)
    (es : List StateJournal.Event) (i : Input p n) :
    Installed s (assemble x c ps es (fill s i)) := by
  let b := assemble x c ps es (fill s i)
  have same : replay s b = replay s i.original := by
    unfold replay
    rw [show policy s b = {policy s i.original with
      resolve := {i.original.scope.resolve with storage := b.scope.resolve.storage}} from rfl]
    exact congrArg (fun q => make q (posted s i.original.steps))
      (stable (policy s i.original) b.scope.resolve.storage i.original.scope.window)
  intro t addr label i' ext
  change b.scope.resolve.storage.observed t addr label i' = _
  rw [same]
  change (if StateReading.external label then
    (if t.address = addr then (fill s i).controls t label i' else none) else _) = _
  rw [ite_eq_left ext]
  rfl

theorem installedAt {es : List StateJournal.Event}
    (split : (prepare s ins).map (assemble x c ps es) = prior ++ b :: later) :
    Installed (ledger s (steps prior)) b := by
  induction prior generalizing s ins with
  | nil =>
    cases ins with
    | nil => contradiction
    | cons i more =>
      cases (List.cons.inj split).1
      exact installed s x c ps es i
  | cons h prior ih =>
    cases ins with
    | nil => contradiction
    | cons i more =>
      simp only [prepare,List.map_cons,List.cons_append,List.cons.injEq] at split
      obtain ⟨rfl,tail⟩ := split
      rw [show steps (_ :: prior) = _ ++ steps prior from List.flatMap_cons,
        SharedSeries.ledger_append]
      exact ih tail

structure Bound (s : Ledger.State n) (b : Block p n) (rows : List (Row n)) : Prop where
  accepted : replay s b = some rows
  certified : Certified (program (policy s b) b.scope.window) (posted s b.steps) rows
  orders : ControlOrder.Checked b.scope.resolve rows
  clockAndScan : ∀ t addr label i, StateReading.external label = true →
    b.scope.resolve.storage.observed t addr label i =
      if t.address = addr then read rows t label i else none
  scheduler : ticks s b = PaymentControl.ticks rows

def Series (s : Ledger.State n) (bs : List (Block p n)) :=
  ∀ prior b later, bs = prior ++ b :: later → ∃ rows, Bound (ledger s (steps prior)) b rows

theorem guarded (pass : check s bs = true) (split : bs = prior ++ b :: later) :
    guardBlock (ledger s (steps prior)) b = true := by
  subst bs
  induction prior generalizing s with
  | nil => exact (Bool.and_eq_true_iff.mp pass).1
  | cons h prior ih =>
    rw [show steps (h :: prior) = h.steps ++ steps prior by simp [steps],SharedSeries.ledger_append]
    exact ih (Bool.and_eq_true_iff.mp pass).2

theorem verified (pass : check s (blocks x c ps (prepare s ins)) = true) :
    Series s (blocks x c ps (prepare s ins)) := by
  intro prior b later split
  have ok := guarded pass split
  have bound : Installed (ledger s (steps prior)) b := by
    simp only [blocks,NativeImageState.intervals,NativeStateCatalog.prepare,List.map_map] at split
    exact installedAt (x := x) (ps := ps) (c := c) (ins := ins)
      (es := StateHistory.journal (tape ((prepare s ins).map (route x)))) split
  unfold guardBlock at ok
  split at ok
  · contradiction
  · rename_i rows replayed
    refine ⟨rows,replayed,PaymentControl.certified replayed,ControlOrder.checked ok,?_,?_⟩
    · intro t addr label i ext
      rw [bound _ _ _ _ ext,replayed]; rfl
    · rw [ticks,replayed]; rfl

end SoraSwap.NativeControl

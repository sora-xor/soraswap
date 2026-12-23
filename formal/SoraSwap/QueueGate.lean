/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueSnapshot

/-! The tag identifies the owner of one physical lane fence. The
push/remove mutex excludes pending cleanup during check and hold.
Each transition touching fee data represents one fee mutex interval.
A writer with a nonempty journal may overlap ordinary cleanup. -/
namespace SoraSwap.QueueGate

open QueueClock (Clock Path)
open QueueSnapshot (View Cut Ready Captured next Job Point Event)
open QueueStore (Store reserve release)
open QueueLifecycle (Result clear)

variable {α : Type}

inductive Stage where
  | begin | membership | world | swept | tip
  deriving DecidableEq

inductive Gate (α : Type) where
  | idle (current : Cut α)
  | lane (current sampled : Cut α)
  | check (current sampled : Cut α) (job : Job α)
  | hold (current sampled : Cut α) (job : Job α) (prior : Store)
  | writer (prior : Cut α) (target : View α) (ids : List Nat) (stage : Stage)

structure Machine (α : Type) where
  gate : Gate α
  fees : Store

def pendingAllowed : Gate α → Prop
  | .check .. | .hold .. => False
  | _ => True

def worldAt (old new : View α) : Stage → View α
  | .begin => old
  | .membership => {old with committed := new.committed}
  | .world | .swept => {new with height := old.height}
  | .tip => new

def physical : Gate α → Cut α
  | .writer c v _ stage => ⟨c.generation + 1,worldAt c.value v stage⟩
  | .idle c | .lane c _ | .check c _ _ | .hold c _ _ _ => c

def published : Gate α → Cut α
  | .writer c v _ .swept | .writer c v _ .tip => next c v
  | .writer c _ _ _ | .idle c | .lane c _ | .check c _ _ | .hold c _ _ _ => c

def committed (g : Gate α) (s : Store) : Store :=
  match g with
  | .hold _ _ _ prior => prior
  | _ => s

def observe (m : Machine α) : Point α := ⟨published m.gate,committed m.gate m.fees⟩

/-- A successful unjournaled State write need not acquire the lane
    fence. It can supersede a sampled view. This constructor never
    changes the stored quote's inputs or releases a pending fee. -/
inductive Refresh (v : View α) : Gate α → Gate α → Prop
  | idle {c} : c.generation + 2 < QueueClock.modulus → Refresh v (.idle c) (.idle (next c v))
  | lane {c r} : c.generation + 2 < QueueClock.modulus →
      Refresh v (.lane c r) (.lane (next c v) r)
  | check {c r x} : c.generation + 2 < QueueClock.modulus →
      Refresh v (.check c r x) (.check (next c v) r x)
  | hold {c r x s} : c.generation + 2 < QueueClock.modulus →
      Refresh v (.hold c r x s) (.hold (next c v) r x s)

inductive Step : Machine α → Event α → Result → Machine α → Prop
  | pause (m) : Step m .silent .skipped m
  | refresh {s g h v} : Refresh v g h → Step ⟨g,s⟩ (.refresh v) .skipped ⟨h,s⟩
  | view {s c r} : Captured c r → Step ⟨.idle c,s⟩ .silent .skipped ⟨.lane c r,s⟩
  | unlock {s c r} : Step ⟨.lane c r,s⟩ .silent .skipped ⟨.idle c,s⟩
  | lock {s c r x} : r.value.committed x.id = false →
      Step ⟨.lane c r,s⟩ .silent .skipped ⟨.check c r x,s⟩
  | cancel {s c r x} : Step ⟨.check c r x,s⟩ .silent .skipped ⟨.lane c r,s⟩
  | deny {s c r x} : reserve s x.id (x.price r.value) = none →
      Step ⟨.check c r x,s⟩ (.enqueue x r false) .refused ⟨.lane c r,s⟩
  | reserveFee {s t c r x} : reserve s x.id (x.price r.value) = some t →
      Step ⟨.check c r x,s⟩ .silent .skipped ⟨.hold c r x s,t⟩
  | insert {s t c r x} :
      Step ⟨.hold c r x s,t⟩ (.enqueue x r true) .queued ⟨.lane c r,t⟩
  | conflict {s t c r x} :
      Step ⟨.hold c r x s,t⟩ (.enqueue x r false) .conflict ⟨.lane c r,release t x.id⟩
  | cleanup {s g i} : pendingAllowed g → Step ⟨g,s⟩ (.release i) .retired ⟨g,release s i⟩
  | start {s c v ids} : ids ≠ [] → QueueClock.beginWrite c.generation = some (c.generation+1) →
      Step ⟨.idle c,s⟩ .silent .skipped ⟨.writer c v ids .begin,s⟩
  | membership {s c v ids} :
      Step ⟨.writer c v ids .begin,s⟩ .silent .skipped ⟨.writer c v ids .membership,s⟩
  | install {s c v ids} :
      Step ⟨.writer c v ids .membership,s⟩ .silent .skipped ⟨.writer c v ids .world,s⟩
  | sweep {s c v ids} : Step ⟨.writer c v ids .world,s⟩ (.publish v ids) .retired
      ⟨.writer c v ids .swept,clear s ids⟩
  | tip {s c v ids} :
      Step ⟨.writer c v ids .swept,s⟩ .silent .skipped ⟨.writer c v ids .tip,s⟩
  | close {s c v ids} :
      Step ⟨.writer c v ids .tip,s⟩ .silent .skipped ⟨.idle (next c v),s⟩

inductive Run : Machine α → List (Event α) → List Result → Machine α → Prop
  | nil (m) : Run m [] [] m
  | cons {m u t e es y ys} : Step m e y u → Run u es ys t → Run m (e :: es) (y :: ys) t

variable {m u t : Machine α} {es fs : List (Event α)} {ys zs : List Result}

theorem append (first : Run m es ys u) (rest : Run u fs zs t) :
    Run m (es ++ fs) (ys ++ zs) t := by
  induction first with
  | nil => exact rest
  | cons h _ ih => exact .cons h (ih rest)

theorem length (run : Run m es ys t) : es.length = ys.length := by
  induction run <;> simp_all

theorem split (run : Run m (es ++ fs) ys t) :
    ∃ u left right, Run m es left u ∧ Run u fs right t ∧ ys = left ++ right := by
  induction es generalizing m ys with
  | nil => exact ⟨m,[],ys,.nil m,run,rfl⟩
  | cons e es ih =>
    cases run with
    | cons step rest =>
      obtain ⟨u,l,r,h,k,rfl⟩ := ih rest
      exact ⟨u,_,r,.cons step h,k,rfl⟩

end SoraSwap.QueueGate

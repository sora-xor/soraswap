/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRecalculation
import SoraSwap.StateHistory

/-! A stronger optional local release. Reconstruct both indexed inputs
    from private point events before running the signed payment check.
    Authenticate one opening and carry writes through the entire series. -/
namespace SoraSwap.NativeStateEvidence
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativeProgram (Store)
open NativeCompact (Record)
open PrivateHistory (Observation)
open SignerTimeline (Population)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open NativeCredentialPrivacy (history unpack pack)
open EdPublic (derive)
open MultiSigner (ledger)
open AssetAccess (Entry)
open AssetPath (Rule)
open StateReading (Frame Controls Query Origin)
open StateHistory (Anchor evidence journal aligned)
open StateCell (Codec)

structure Interval (p : Population) (n : Nat) where
  original : Block p n
  controls : Controls
  frames : List Frame

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {ins : List (Interval p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record} {c : Codec}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {anchor : Anchor} {ps : List StatePoint.Proof} {db : StatePoint.Store}

def install (c : Codec) (x : Interval p n) :=
  NativeRecalculation.replace
    (StateReading.resolve c x.controls x.frames x.original.scope.resolve) x.original

def policy (s : Ledger.State n) (b : Block p n) : PostedHistory.Policy n :=
  ⟨b.scope.network,b.scope.users,b.scope.resolve,NativeSeriesProof.approvals s b⟩

def check (c : Codec) : Ledger.State n → List (Interval p n) → Bool
  | _,[] => true
  | s,x :: more =>
    aligned c (policy s (install c x)) x.frames (StateHistory.committed s x.original.steps) &&
      check c (ledger s x.original.steps) more

def tape (ins : List (Interval p n)) := ins.flatMap Interval.frames

def release (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof) :=
  let c := Codec.mk profile d.chain
  if StateHistory.accepts anchor ps (tape ins) && check c s ins then
    NativeRecalculation.release table fs d plans s w (ins.map (install c)) xs a
  else none

variable {profile : IdSyntax.Profile}

theorem release_iff :
    release table fs d plans s w ins xs a profile anchor ps = some os ↔
    StateHistory.accepts anchor ps (tape ins) = true ∧ check ⟨profile,d.chain⟩ s ins = true ∧
    NativeRecalculation.release table fs d plans s w (ins.map (install ⟨profile,d.chain⟩)) xs a =
      some os := by
  simp [release,and_assoc]

theorem unchanged (ins : List (Interval p n)) :
    steps (ins.map (install c)) = steps (ins.map Interval.original) := by
  simp only [steps,List.flatMap_map]
  rfl

theorem linked (seen : Linked derive (ins.map Interval.original) xs) :
    Linked derive (ins.map (install c)) xs :=
  ⟨seen.native,by rw [unchanged,seen.order]⟩

theorem execution (ran : Runs d s w (ins.map Interval.original) z) :
    Runs d s w (ins.map (install c)) z := by
  induction ins generalizing s w with
  | nil => exact ran
  | cons x more ih =>
    cases ran with
    | cons one tail => exact .cons ⟨one.initial,one.budget,one.execution⟩ (ih tail)

theorem visible (ins : List (Interval p n)) :
    history d s w (ins.map (install c)) = history d s w (ins.map Interval.original) := by
  induction ins generalizing s w with
  | nil => rfl
  | cons x more ih =>
    simp only [List.map_cons,history,ih]
    rfl

theorem recovered (seen : Linked derive (ins.map Interval.original) xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release table fs d plans s w ins xs a profile anchor ps = some os) :
    os.map unpack = history d s w (ins.map Interval.original) ∧
      (history d s w (ins.map Interval.original)).map pack = os := by
  obtain ⟨left,right⟩ := NativeRecalculation.recovered (linked seen) codec (release_iff.mp ok).2.2
  rw [visible] at left right
  exact ⟨left,right⟩

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {cfg : Settings m} {other : List (Plan m)} {initial : Ledger.State m} {u : Store}
    {more : List (Interval q m)} {ys : List (Observation q)} {b : Inspection}
    {otherProfile : IdSyntax.Profile} {h : Anchor} {qs : List StatePoint.Proof}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive (ins.map Interval.original) xs)
    (two : Linked derive (more.map Interval.original) ys) :
    let x := release table fs d plans s w ins xs a profile anchor ps
    let y := release tbl gs cfg other initial u more ys b otherProfile h qs
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true →
      history d s w (ins.map Interval.original) = history cfg initial u (more.map Interval.original)) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

def Source (c : Codec) (image : StateJournal.Image) (x : Interval p n)
    (t : AssetIntent.Ticket) (addr : String) (q : Query) (v : Option AssetValues.Value) :=
  ∃ left f right, x.frames = left ++ f :: right ∧ f.ticket = t ∧ t.address = addr ∧
    ∃ a ∈ f.selectors, a.query = q ∧
      Origin c t ((journal left).foldl StateJournal.apply image) f.events q a.event v

structure Bound (c : Codec) (s : Ledger.State n) (image : StateJournal.Image)
    (x : Interval p n) : Prop where
  unique : (x.frames.map Frame.ticket).Nodup
  approved : StateHistory.pairs c (policy s (install c x)) x.frames
    (StateHistory.committed s x.original.steps) = true
  cells : ∀ t addr label k i v,
    (install c x).scope.resolve.storage.amountAt t addr label k i = some v →
    Source c image x t addr ⟨i,label,some k⟩ v
  scalars : ∀ t addr label i v, StateReading.external label = false →
    (install c x).scope.resolve.storage.observed t addr label i = some v →
    Source c image x t addr ⟨i,label,none⟩ (some v)

def BoundSeries (c : Codec) (s : Ledger.State n) (image : StateJournal.Image)
    (ins : List (Interval p n)) :=
  ∀ left x right, ins = left ++ x :: right →
    Bound c (ledger s (steps (left.map Interval.original)))
      ((journal (tape left)).foldl StateJournal.apply image) x

theorem bindings {image : StateJournal.Image} (pass : check c s ins = true)
    (valid : StateJournal.Valid image (journal (tape ins))) :
    BoundSeries c s image ins := by
  intro left x right cut
  subst ins
  have eq : journal (tape (left ++ x :: right)) =
      journal (tape left) ++ (journal x.frames ++ journal (tape right)) := by simp [journal,tape]
  rw [eq] at valid
  have sub := StateHistory.head (StateHistory.portion valid)
  have hit : aligned c (policy (ledger s (steps (left.map Interval.original))) (install c x))
      x.frames (StateHistory.committed (ledger s (steps (left.map Interval.original))) x.original.steps)
      = true := by
    clear sub valid eq
    induction left generalizing s with
    | nil => exact (Bool.and_eq_true_iff.mp pass).1
    | cons y more ih =>
      have split : steps ((y :: more).map Interval.original) =
          y.original.steps ++ steps (more.map Interval.original) := by simp [steps]
      rw [split,SharedSeries.ledger_append]
      exact ih (Bool.and_eq_true_iff.mp pass).2
  obtain ⟨unique,pairs⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨of_decide_eq_true unique,pairs,?_,?_⟩
  · intro t addr label k i v ok
    exact StateHistory.origin sub ok
  · intro t addr label i v localKey ok
    exact StateHistory.origin sub (StateReading.scalar (ρ := x.original.scope.resolve)
      (controls := x.controls) localKey ok)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store) : Prop where
  signed : NativeRecalculation.Report entries table fs d plans s w
    (ins.map (install ⟨profile,d.chain⟩)) z os xs a
  host : anchor.actual = (tape ins).map evidence
  minimal : ps.map StatePoint.Proof.path = StateJournal.needed (journal (tape ins))
  valid : StateJournal.Valid (StatePoint.read db) (journal (tape ins))
  sources : BoundSeries ⟨profile,d.chain⟩ s (StatePoint.read db) ins

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (ins : List (Interval p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store),
    Linked derive (ins.map Interval.original) xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w (ins.map Interval.original) z →
    anchor.root = StatePoint.commitment db → StatePoint.size db < 2^64 →
    ¬ StateJournal.ConflictAt db ps →
    release table fs d plans s w ins xs a profile anchor ps = some os →
    Report entries table fs d plans s w ins z os xs a profile anchor ps db

theorem verified (prior : NativeRecalculation.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w ins z os xs a profile anchor ps db seen given codec initial safe ran root fits clear ok
  obtain ⟨cert,pass,released⟩ := release_iff.mp ok
  obtain ⟨host,valid,minimal⟩ := StateHistory.sound root fits clear cert
  exact ⟨prior d plans s w _ z os xs a (linked seen) given codec initial safe (execution ran) released,
    host,minimal,valid,bindings pass valid⟩

end SoraSwap.NativeStateEvidence

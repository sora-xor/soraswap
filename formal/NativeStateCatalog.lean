/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStateEvidence
import SoraSwap.StateCatalog

/-! An additional release for series using one stable principal catalog.
    Bind account, asset and map lookups to the same opening as the indexed
    reads. Keep the supplied identity and deployment directories explicit. -/
namespace SoraSwap.NativeStateCatalog
open NativeStateEvidence (Interval install tape)
open StateHistory (Anchor journal)
open StateCell (Codec)
open StateCatalog (Registry)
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
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {ins : List (Interval p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record} {c : Codec}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {anchor : Anchor} {ps : List StatePoint.Proof} {db : StatePoint.Store}
  {profile : IdSyntax.Profile} {owners : Registry} {es : List StateJournal.Event}

def set (c : Codec) (owners : Registry) (ps : List StatePoint.Proof) (es : List StateJournal.Event)
    (x : Interval p n) : Interval p n :=
  let b := x.original
  { x with original := { b with scope := { b.scope with
      resolve := StateCatalog.resolve c owners ps es b.scope.resolve } } }

def prepare (c : Codec) (owners : Registry) (ps : List StatePoint.Proof)
    (ins : List (Interval p n)) := ins.map (set c owners ps (journal (tape ins)))

def known (owners : Registry) (ins : List (Interval p n)) :=
  (tape ins).all fun f => decide (owners f.ticket.address = some f.ticket.contract)

def release (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (owners : Registry) (anchor : Anchor) (ps : List StatePoint.Proof) :=
  if known owners ins then
    NativeStateEvidence.release table fs d plans s w (prepare ⟨profile,d.chain⟩ owners ps ins)
      xs a profile anchor ps
  else none

theorem release_iff :
    release table fs d plans s w ins xs a profile owners anchor ps = some os ↔
    (∀ f ∈ tape ins, owners f.ticket.address = some f.ticket.contract) ∧
      NativeStateEvidence.release table fs d plans s w (prepare ⟨profile,d.chain⟩ owners ps ins)
        xs a profile anchor ps = some os := by
  simp [release,known,List.all_eq_true]

theorem frames (ins : List (Interval p n)) : tape (prepare c owners ps ins) = tape ins := by
  simp only [prepare,tape,List.flatMap_map]
  rfl

theorem linked (seen : Linked derive (ins.map Interval.original) xs) :
    Linked derive ((prepare c owners ps ins).map Interval.original) xs := by
  refine ⟨seen.native,?_⟩
  rw [seen.order]
  simp only [prepare,steps,List.flatMap_map]
  rfl

theorem execution (ran : Runs d s w (ins.map Interval.original) z) :
    Runs d s w ((ins.map (set c owners ps es)).map Interval.original) z := by
  induction ins generalizing s w with
  | nil => exact ran
  | cons x more ih =>
    cases ran with
    | cons one tail => exact .cons ⟨one.initial,one.budget,one.execution⟩ (ih tail)

theorem visible (ins : List (Interval p n)) :
    history d s w ((ins.map (set c owners ps es)).map Interval.original) =
      history d s w (ins.map Interval.original) := by
  induction ins generalizing s w with
  | nil => rfl
  | cons x more ih =>
    simp only [List.map_cons,history,ih]
    rfl

theorem recovered (seen : Linked derive (ins.map Interval.original) xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release table fs d plans s w ins xs a profile owners anchor ps = some os) :
    os.map unpack = history d s w (ins.map Interval.original) ∧
      (history d s w (ins.map Interval.original)).map pack = os := by
  have result := NativeStateEvidence.recovered (linked seen) codec (release_iff.mp ok).2
  simpa only [prepare,visible] using result

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {cfg : Settings m} {other : List (Plan m)} {initial : Ledger.State m} {u : Store}
    {more : List (Interval q m)} {ys : List (Observation q)} {b : Inspection}
    {otherProfile : IdSyntax.Profile} {h : Anchor} {qs : List StatePoint.Proof} {dir : Registry}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive (ins.map Interval.original) xs)
    (two : Linked derive (more.map Interval.original) ys) :
    let x := release table fs d plans s w ins xs a profile owners anchor ps
    let y := release tbl gs cfg other initial u more ys b otherProfile dir h qs
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true →
      history d s w (ins.map Interval.original) = history cfg initial u (more.map Interval.original)) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

theorem bound (root : anchor.root = StatePoint.commitment db) (fits : StatePoint.size db < 2^64)
    (safe : ¬ StateJournal.ConflictAt db ps)
    (ok : release table fs d plans s w ins xs a profile owners anchor ps = some os) :
    let codec := Codec.mk profile d.chain
    ∀ b ∈ (prepare codec owners ps ins).map (install codec),
      StateCatalog.Bound codec owners (StatePoint.read db) (journal (tape ins)) b.scope.resolve := by
  have pass := (NativeStateEvidence.release_iff.mp (release_iff.mp ok).2).1
  have checked := (Bool.and_eq_true_iff.mp pass).2
  rw [root,frames] at checked
  have opened := StateJournal.opened fits
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2 safe
  intro codec b mem
  obtain ⟨y,inList,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp inList
  exact StateCatalog.preserved (controls := x.controls) (fs := x.frames)
    (StateCatalog.bound (ρ := x.original.scope.resolve) opened)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (ins : List (Interval p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) (profile : IdSyntax.Profile) (owners : Registry)
    (anchor : Anchor) (ps : List StatePoint.Proof) (db : StatePoint.Store),
    Linked derive (ins.map Interval.original) xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w (ins.map Interval.original) z →
    anchor.root = StatePoint.commitment db → StatePoint.size db < 2^64 →
    ¬ StateJournal.ConflictAt db ps →
    release table fs d plans s w ins xs a profile owners anchor ps = some os →
    let codec := Codec.mk profile d.chain
    let prepared := prepare codec owners ps ins
    (∀ f ∈ tape ins, owners f.ticket.address = some f.ticket.contract) ∧
    NativeStateEvidence.Report entries table fs d plans s w prepared z os xs a profile anchor ps db ∧
      ∀ b ∈ prepared.map (install codec),
        StateCatalog.Bound codec owners (StatePoint.read db) (journal (tape ins)) b.scope.resolve

theorem verified (prior : NativeStateEvidence.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w ins z os xs a profile owners anchor ps db seen given codec
    initial safe ran root fits clear ok
  obtain ⟨registered,pass⟩ := release_iff.mp ok
  exact ⟨registered,prior d plans s w _ z os xs a profile anchor ps db (linked seen) given codec
    initial safe (execution ran) root fits clear pass,bound root fits clear ok⟩

/-- Replace every legacy account, asset, map and indexed value source.
    Import routing, identifiers, subjects, asset scales and controls stay fixed. -/
def replace (other : AssetInstruction.Instances n) (x : Interval p n) : Interval p n :=
  let b := x.original
  let ρ := b.scope.resolve
  let st := { ρ.storage with
    accountAt := other.accountAt
    assetAt := other.assetAt
    mapAt := other.mapAt
    observed := other.observed
    amountAt := other.amountAt }
  { x with original := { b with scope := { b.scope with resolve := { ρ with storage := st } } } }

theorem unaffected (other : AssetInstruction.Instances n) (ins : List (Interval p n)) :
    release table fs d plans s w (ins.map (replace other)) xs a profile owners anchor ps =
      release table fs d plans s w ins xs a profile owners anchor ps := by
  have eq : tape (ins.map (replace other)) = tape ins := by
    simp only [tape,List.flatMap_map]
    rfl
  have same (c : Codec) (es : List StateJournal.Event) (us : List (Interval p n)) (s : Ledger.State n) :
      NativeStateEvidence.check c s ((us.map (replace other)).map (set c owners ps es)) =
        NativeStateEvidence.check c s (us.map (set c owners ps es)) := by
    induction us generalizing s with
    | nil => rfl
    | cons x more ih =>
      simp only [List.map_cons,NativeStateEvidence.check,ih]
      rfl
  unfold release known NativeStateEvidence.release
  simp only [frames,eq]
  simp only [prepare,eq,same]
  simp only [List.map_map]
  rfl

end SoraSwap.NativeStateCatalog

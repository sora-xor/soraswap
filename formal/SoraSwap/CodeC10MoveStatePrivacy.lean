/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveEvidence
import SoraSwap.CodeC10MoveReleaseHistory

/-!
Local C10 payment evidence. For one trusted store and staged prefix the
queried paths and bytes are fixed. Across stores the helper can observe
only the asset records it reads and the presence of the margin vault.
The proofs compare helper observations, not the openings, commitments
or the complete journal supplied to the checker.
-/
namespace SoraSwap.CodeC10MoveStatePrivacy
open CodeC10Policy (Loaded)
open CodeMoveSpec (Call)
open CodeC10Moves (Bundle dispatch)
open CodeC10MoveEvidence (Data openRow build)
open CodeC10MoveOpening (check verify typed)
open CodeMoveStorage (Field Snapshot location read present host)
open CodeMoveOpening (keys staged journal observations)
open CodeMoveSnapshot (Supports)
open CodeC10MovePrivacy (observe)
open CodeC10MoveRelease (capture)
open StatePoint (Store Proof commitment)
open StateRoot (Bytes)
open StateJournal (Image Event)

variable {n : Nat} {s t : Snapshot} {c c' : Call n} {f : Field} {m name : String}
  {files : List Loaded} {o : Ledger.Op n} {d e : Data} {db db' : Store} {es : List Event}

/-- No equality of the snapshot's supplied conversion functions is
    needed. C10 fixes the integer conversion before reading the host. -/
structure Settings (s t : Snapshot) (c : Call n) : Prop where
  codec : s.codec = t.codec
  resolve : s.resolve = t.resolve
  instanceAt : ∀ f m, (f,m) ∈ keys c → s.address f.kind = t.address f.kind

structure Trusted (d : Data) (db : Store) : Prop where
  fits : StatePoint.size db < 2^64
  conflictFree : ¬ StateJournal.ConflictAt db d.points
  root : d.root = commitment db

def environment (s : Snapshot) := host (typed s)

structure Behavior (files : List Loaded) (s t : Snapshot) (c : Call n) : Prop where
  accepted : verify files s c = verify files t c
  observation : observe files (environment s) c = observe files (environment t) c
  fields : capture files (environment s) c = capture files (environment t) c
  payment : dispatch files (environment s) c = dispatch files (environment t) c

theorem opened :
    openRow files name o d = some c ↔
      build name d.market o = some c ∧ check files d.state c d.root d.prior d.points = true := by
  unfold openRow
  cases build name d.market o with
  | none => simp
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def]
    split
    · rename_i good
      change some x = some c ↔ some x = some c ∧ _
      simp only [Option.some.injEq]
      exact ⟨fun eq => ⟨eq,eq ▸ good⟩,And.left⟩
    · rename_i bad
      change none = some c ↔ some x = some c ∧ _
      refine ⟨by intro impossible; contradiction,?_⟩
      rintro ⟨eq,yes⟩
      cases Option.some.inj eq
      exact (bad yes).elim

theorem paid (pass : openRow files name o d = some c) : verify files d.state c = true :=
  (Bool.and_eq_true_iff.mp (opened.mp pass).2).1

/-- Even if the two sets of point proofs differ, a shared payment and
    market determine the same helper, operands and perps integer. -/
theorem same_call (market : d.market = e.market)
    (left : openRow files name o d = some c) (right : openRow files name o e = some c') :
    c = c' := by
  have first := (opened.mp left).1
  rw [market,(opened.mp right).1] at first
  exact (Option.some.inj first).symm

/-- The exact raw data for each requested path come from the trusted
    store with the given earlier writes and deletes applied. -/
theorem anchored (ok : Bundle files) (trust : Trusted d db)
    (pass : openRow files name o d = some c) :
    verify files (staged d.state db d.prior) c = true ∧
    (∀ f m, (f,m) ∈ keys c →
      CodeMoveOpening.EqualAt d.state (staged d.state db d.prior).db f m) ∧
    ∀ p, p ∈ d.points.map Proof.path ↔ p ∈ StateJournal.needed (journal d.state d.prior c) := by
  have proof := (opened.mp pass).2
  rw [trust.root] at proof
  obtain ⟨good,valid,_,required⟩ := CodeC10MoveOpening.bound ok trust.fits trust.conflictFree proof
  exact ⟨good,fun _ _ hit => CodeMoveOpening.agrees valid hit,required⟩

def Resolved (s : Snapshot) (c : Call n) :=
  ∀ f m, (f,m) ∈ keys c →
    present s f m = true ∧ (f ≠ .vault → read s f m = some c.asset)

/-- The asset is decoded at every asset selector. The margin vault
    lookup establishes only the existence of its record. -/
theorem resolved (ok : Bundle files) (yes : verify files s c = true) : Resolved s c := by
  have support := ((CodeC10MoveOpening.exact_check ok).mp yes).2
  intro field market hit
  cases k : c.kind <;> simp [Supports,keys,k] at support hit
  case cover =>
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨(CodeMoveStorage.loaded support.2).1,fun _ => support.2⟩
  case options =>
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨(CodeMoveStorage.loaded support.2).1,fun _ => support.2⟩
  case margin =>
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(CodeMoveStorage.loaded support.2).1,fun _ => support.2⟩
    · exact ⟨support.1,fun impossible => (impossible rfl).elim⟩
    · exact ⟨(CodeMoveStorage.loaded support.2).1,fun _ => support.2⟩

def EqualFields (s t : Snapshot) (c : Call n) :=
  ∀ f m, (f,m) ∈ keys c →
    present s f m = present t f m ∧ (f ≠ .vault → read s f m = read t f m)

set_option maxHeartbeats 1200000 in
theorem observations_equal (ok : Bundle files) (same : EqualFields s t c) :
    Behavior files s t c := by
  have footprint : CodeMoveFootprint.Same (typed s) (typed t) c := by
    cases k : c.kind <;> simp only [CodeMoveFootprint.Same,k] <;> try exact True.intro
    case perps => rfl
    case cover => exact (same .cover "" (by simp [keys,k])).2 (by decide)
    case options => exact (same .options "" (by simp [keys,k])).2 (by decide)
    case margin =>
      have a := same .collateral c.market (by simp [keys,k])
      exact ⟨a.1,(same .vault c.market (by simp [keys,k])).1,a.2 (by decide)⟩
  obtain ⟨seen,sent⟩ := CodeC10MoveOpening.private_records ok footprint
  refine ⟨?_,seen,?_,sent⟩
  · apply Bool.eq_iff_iff.mpr
    rw [CodeC10MoveOpening.exact_check ok,CodeC10MoveOpening.exact_check ok]
    cases k : c.kind <;> simp only [Supports,CodeMoveFootprint.Same,k] at footprint ⊢
    case cover => rw [footprint]
    case options => rw [footprint]
    case margin => rw [footprint.2.1,footprint.2.2]
    all_goals rfl
  · rw [capture,capture,environment,environment,seen]

/-- Two accepted snapshots for the same payment already agree on the
    decoded selectors, even when their raw vault records differ. -/
theorem verified (ok : Bundle files) (left : verify files s c = true)
    (right : verify files t c = true) : EqualFields s t c ∧ Behavior files s t c := by
  suffices fields : EqualFields s t c from ⟨fields,observations_equal ok fields⟩
  intro f m hit
  obtain ⟨a,x⟩ := resolved ok left f m hit
  obtain ⟨b,y⟩ := resolved ok right f m hit
  exact ⟨a.trans b.symm,fun h => (x h).trans (y h).symm⟩

/-- Both accepted rows bind to the trusted staged state on each query.
    Only the queried reader settings need agree. The supplied snapshots
    may disagree on every other path and on their conversion functions. -/
def Paths (s t : Snapshot) (c : Call n) :=
  ∀ f m, (f,m) ∈ keys c → ∃ path value,
    location s f m = some path ∧ location t f m = some path ∧
    s.db path = some value ∧ t.db path = some value ∧
    (f ≠ .vault → read s f m = some c.asset ∧ read t f m = some c.asset)

theorem address (reader : Settings s t c) (hit : (f,m) ∈ keys c) :
    location s f m = location t f m := by
  rw [location,location,reader.codec,reader.instanceAt _ _ hit]

theorem paths (ok : Bundle files) (leftDB : Trusted d db) (rightDB : Trusted e db)
    (prior : d.prior = e.prior) (reader : Settings d.state e.state c)
    (left : openRow files name o d = some c) (right : openRow files name o e = some c) :
    Paths d.state e.state c := by
  intro f m hit
  obtain ⟨presentA,assetA⟩ := resolved ok (paid left) f m hit
  obtain ⟨path,pos,found⟩ := Option.bind_eq_some_iff.mp (Option.isSome_iff_exists.mp presentA).choose_spec
  have pos' := (address reader hit).symm.trans pos
  have a := (anchored ok leftDB left).2.1 f m hit path pos
  have b := (anchored ok rightDB right).2.1 f m hit path pos'
  change d.prior.foldl StateJournal.apply (StatePoint.read db) path = _ at a
  rw [prior] at a
  refine ⟨path,_,pos,pos',found,b.symm.trans (a.trans found),?_⟩
  exact fun field => ⟨assetA field,(resolved ok (paid right) f m hit).2 field⟩

theorem same_journal (same : Paths s t c) :
    journal s es c = journal t es c := by
  suffices obs : observations s (keys c) = observations t (keys c) by rw [journal,journal,obs]
  rw [observations,observations,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨f,m⟩ hit
  obtain ⟨p,value,a,b,l,r,_⟩ := same f m hit
  simp only [a,b,Option.toList_some,List.map_cons,List.map_nil,l,r]

structure Fixed (files : List Loaded) (d e : Data) (db : Store) (c : Call n) : Prop where
  queried : Paths d.state e.state c
  transcript : journal d.state d.prior c = journal e.state e.prior c
  openings : ∀ p, p ∈ d.points.map Proof.path ↔ p ∈ e.points.map Proof.path
  supplied : Behavior files d.state e.state c
  replayed : Behavior files (staged d.state db d.prior) (staged e.state db e.prior) c

theorem deterministic (ok : Bundle files) (leftDB : Trusted d db) (rightDB : Trusted e db)
    (market : d.market = e.market) (prior : d.prior = e.prior) (reader : Settings d.state e.state c)
    (left : openRow files name o d = some c) (right : openRow files name o e = some c') :
    c = c' ∧ Fixed files d e db c := by
  cases same_call market left right
  have exactPaths := paths ok leftDB rightDB prior reader left right
  have same := same_journal (es := e.prior) exactPaths
  rw [← prior] at same
  obtain ⟨x,_,p⟩ := anchored ok leftDB left
  obtain ⟨y,_,q⟩ := anchored ok rightDB right
  refine ⟨rfl,exactPaths,by rw [← prior]; exact same,?_,
    (verified ok (paid left) (paid right)).2,(verified ok x y).2⟩
  intro path
  rw [p,q,← prior,same]

/-- Acceptance under distinct commitments does not require equal
    vault data, raw asset encodings, addresses or unrelated fields.
    This result concerns the helper and decoded values only. -/
theorem different_stores (ok : Bundle files) (leftDB : Trusted d db) (rightDB : Trusted e db')
    (market : d.market = e.market)
    (left : openRow files name o d = some c) (right : openRow files name o e = some c') :
    c = c' ∧ Behavior files d.state e.state c ∧
    EqualFields (staged d.state db d.prior) (staged e.state db' e.prior) c ∧
    Behavior files (staged d.state db d.prior) (staged e.state db' e.prior) c := by
  cases same_call market left right
  exact ⟨rfl,(verified ok (paid left) (paid right)).2,
    verified ok (anchored ok leftDB left).1 (anchored ok rightDB right).1⟩

/-- Compare openings before running the checker. On the vault key
    only presence matters. All other queried records must match. -/
def Relevant (f : Field) (a b : Option Bytes) :=
  if f = .vault then a.isSome = b.isSome else a = b

def Written (es : List Event) (path : Bytes) :=
  ∃ event ∈ es, ∃ value, event.write = some (path,value)

theorem shadow {a b : Image} {path : Bytes}
    (same : ¬ Written es path → Relevant f (a path) (b path)) :
    Relevant f ((es.foldl StateJournal.apply a) path) ((es.foldl StateJournal.apply b) path) := by
  induction es generalizing a b with
  | nil => exact same (by simp [Written])
  | cons event rest ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    intro fresh
    cases w : event.write with
    | none =>
      simp only [StateJournal.apply,w]
      exact same (by simp [Written,w] at fresh ⊢; exact fresh)
    | some pair =>
      obtain ⟨k,value⟩ := pair
      by_cases hit : path = k
      · simp [StateJournal.apply,w,StateJournal.update,hit,Relevant]
      · simp only [StateJournal.apply,w,StateJournal.update,ite_eq_right hit]
        apply same
        rintro ⟨op,mem,v,yes⟩
        rcases List.mem_cons.mp mem with rfl | later
        · rw [w] at yes
          exact hit (congrArg Prod.fst (Option.some.inj yes)).symm
        · exact fresh ⟨op,later,v,yes⟩

/-- A single path comparison supplies the typed read when it is used.
    An absent location is shared by both readers as well. -/
theorem read_at (reader : Settings s t c) (hit : (f,m) ∈ keys c)
    (same : ∀ p, location s f m = some p → Relevant f (s.db p) (t.db p)) :
    present s f m = present t f m ∧ (f ≠ .vault → read s f m = read t f m) := by
  have loc := address reader hit
  unfold present CodeMoveStorage.read
  rw [← loc,reader.codec,reader.resolve]
  cases pos : location s f m with
  | none => exact ⟨rfl,fun _ => rfl⟩
  | some p =>
    have values := same p pos
    by_cases vault : f = .vault
    · rw [Relevant,ite_eq_left vault] at values
      exact ⟨values,fun h => (h vault).elim⟩
    · rw [Relevant,ite_eq_right vault] at values
      simp [values]

/-- The two stores may differ anywhere except the unshadowed inputs.
    This includes changes to balances or records of unrelated users,
    or to the payload of an existing vault. The result also preserves
    rejection, without assuming either call has passed verification. -/
theorem unused_state (ok : Bundle files) (reader : Settings s t c)
    (same : ∀ f m, (f,m) ∈ keys c → ∀ p, location s f m = some p → ¬ Written es p →
      Relevant f (StatePoint.read db p) (StatePoint.read db' p)) :
    Behavior files (staged s db es) (staged t db' es) c := by
  apply observations_equal ok
  intro field market hit
  have settings : Settings (staged s db es) (staged t db' es) c :=
    ⟨reader.codec,reader.resolve,reader.instanceAt⟩
  exact read_at settings hit (fun p pos => shadow (same field market hit p pos))

/-- With identical opening evidence, replacing only unqueried snapshot
    bytes preserves openRow itself, including a refusal. Here the queried
    vault bytes must also agree because the journal carries the full get. -/
theorem replace_snapshot (ok : Bundle files) (built : build name d.market o = some c)
    (reader : Settings d.state t c)
    (raw : ∀ f m, (f,m) ∈ keys c → ∀ p, location d.state f m = some p → d.state.db p = t.db p) :
    openRow files name o d = openRow files name o {d with state := t} ∧
      Behavior files d.state t c := by
  have behavior : Behavior files d.state t c := by
    apply observations_equal ok
    intro field market hit
    apply read_at reader hit
    intro p pos
    simp [Relevant,raw field market hit p pos]
  have obs : observations d.state (keys c) = observations t (keys c) := by
    rw [observations,observations,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨f,m⟩ hit
    simp only [← address reader hit]
    cases pos : location d.state f m with
    | none => rfl
    | some path => simp [raw f m hit path pos]
  refine ⟨?_,behavior⟩
  simp only [openRow,built,Option.bind_eq_bind,Option.bind_some,check,behavior.accepted,journal,obs]
  rfl

/-- Instantiating the payment bundle gives both the fixed-root result
    and the weaker cross-store observation guarantee for all helpers. -/
def Disclosure (images : List Loaded) : Prop :=
  ∀ {n : Nat} {d e : Data} {db : Store} {name : String} {o : Ledger.Op n} {c c' : Call n},
    Trusted d db → d.market = e.market →
    openRow images name o d = some c → openRow images name o e = some c' →
    c = c' ∧ Behavior images d.state e.state c ∧
    (Trusted e db → d.prior = e.prior → Settings d.state e.state c → Fixed images d e db c) ∧
    ∀ db', Trusted e db' →
      Behavior images (staged d.state db d.prior) (staged e.state db' e.prior) c

theorem disclosure (ok : Bundle files) : Disclosure files := by
  intro n d e db name o c c' trust market left right
  cases same_call market left right
  exact ⟨rfl,(verified ok (paid left) (paid right)).2,
    fun second prior reader => (deterministic ok trust second market prior reader left right).2,
    fun _ second => (different_stores ok trust second market left right).2.2.2⟩

end SoraSwap.CodeC10MoveStatePrivacy

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSignedOperations

/-! Determine the readings at any physical boundary from a single
released record. No signing evidence or complete opening ledger is
needed by the query. Its values are restricted to this record's read set. -/
namespace SoraSwap.NativeOperationReadings
open Iroha (LedgerEvent replay)
open NativeReadSet (take restore Snapshot)
open NativeCompact (Record)
open NativeEffects (trace)
open NativeSlice (rows)
open NativePortfolioProof (events)
open NativeSeriesProof (Certified)
open NativeCredentialPrivacy (history unpack)

variable {l u v f : Iroha.Ledger} {o other : Record} {os front back : List Record}
  {pre post : List LedgerEvent} {i : Nat}

def stream (o : Record) := trace (rows o.groups)

/-- The domain is fixed for the whole record. A result never represents
    any balance, specification, supply or account omitted from that domain. -/
def read (o : Record) (i : Nat) : Option Snapshot :=
  if i ≤ (stream o).length then
    (replay ((stream o).take i) (restore o.opening)).toOption.map (take (stream o))
  else none

structure Recorded (l : Iroha.Ledger) (o : Record) (f : Iroha.Ledger) : Prop where
  opening : take (stream o) l = o.opening
  full : replay (stream o) l = .ok f

theorem answers (initial : take (stream o) l = o.opening)
    (split : stream o = pre ++ post) (ok : replay pre l = .ok u) :
    read o pre.length = some (take (stream o) u) := by
  have same := NativeEffectPrivacy.outcomes (NativeReadSet.agree (stream o) l) pre
    (fun x mem => by rw [split]; exact List.mem_append_left _ mem)
  rw [ok,initial] at same
  have bound : pre.length ≤ (stream o).length := by simp [split]
  have head : (stream o).take pre.length = pre := by rw [split,List.take_left]
  rw [read,ite_eq_left bound,head]
  cases localRun : replay pre (restore o.opening) with
  | error => rw [localRun] at same; contradiction
  | ok b =>
    rw [localRun] at same
    exact congrArg some ((NativeReadSet.iff _ _ _).mp same).symm

theorem read_iff (held : Recorded l o f) :
    read o i = some (take (stream o) u) ↔
      i ≤ (stream o).length ∧ ∃ b,
        replay ((stream o).take i) l = .ok b ∧ replay ((stream o).drop i) b = .ok f ∧
        NativeEffectPrivacy.Agree (stream o) b u := by
  by_cases bound : i ≤ (stream o).length
  · have split := (List.take_append_drop i (stream o)).symm
    have ran := held.full
    rw [split,Iroha.replay_append] at ran
    cases hit : replay ((stream o).take i) l with
    | error => simp [hit] at ran
    | ok b =>
      have back : replay ((stream o).drop i) b = .ok f := by simpa only [hit] using ran
      have visible := answers held.opening split hit
      rw [List.length_take,Nat.min_eq_left bound] at visible
      simp only [visible,Option.some.injEq,bound,true_and,Except.ok.injEq,NativeReadSet.iff]
      exact ⟨fun eq => ⟨b,rfl,back,eq⟩,fun ⟨_,rfl,_,eq⟩ => eq⟩
  · simp [read,bound]

theorem domain (held : Recorded l o f) : (read o i).isSome = true ↔ i ≤ (stream o).length := by
  constructor
  · intro yes
    by_cases bad : i ≤ (stream o).length
    · exact bad
    simp [read,bad] at yes
  · intro bound
    have ran := held.full
    rw [← List.take_append_drop i (stream o),Iroha.replay_append] at ran
    cases hit : replay ((stream o).take i) l with
    | error => simp [hit] at ran
    | ok b =>
      have same := answers held.opening (List.take_append_drop i (stream o)).symm hit
      rw [List.length_take,Nat.min_eq_left bound] at same
      rw [same]
      rfl

theorem zero (held : Recorded l o f) : read o 0 = some o.opening := by
  rw [← held.opening]
  exact answers (pre := []) (post := stream o) held.opening rfl rfl

/-- Call groups plus the answers contain exactly the record information. -/
theorem disclosure (one : Recorded l o f) (two : Recorded u other v) :
    o = other ↔ o.groups = other.groups ∧ ∀ i, read o i = read other i := by
  constructor
  · rintro rfl
    exact ⟨rfl,fun _ => rfl⟩
  · rintro ⟨groups,values⟩
    have same := Option.some.inj ((zero one).symm.trans ((values 0).trans (zero two)))
    cases o
    cases other
    rw [Record.mk.injEq]
    exact ⟨groups,same⟩

variable {n : Nat} {p : SignerTimeline.Population} {entries : List AssetAccess.Entry}
  {table : List AssetPath.Rule} {fs : List AssetBinding.Function} {d : NativeSeries.Settings n}
  {bs : List (NativeSeries.Block p n)} {s : Ledger.State n} {w z : NativeProgram.Store}
  {plans : List (NativePortfolio.Plan n)} {xs : List (PrivateHistory.Observation p)}
  {a : NativePrivateRelease.Inspection}

inductive Chain : Iroha.Ledger → List Record → Iroha.Ledger → Prop where
  | nil (l : _) : Chain l [] l
  | cons {l u v o os : _} : Recorded l o u → Chain u os v → Chain l (o :: os) v

theorem chain (intervals : Certified entries table fs d s w bs z os)
    (visible : os.map unpack = history d s w bs) :
    Chain w.numeric.ledger os z.numeric.ledger := by
  induction intervals with
  | nil => exact .nil _
  | @cons s w b bs z o os first _ ih =>
    rw [List.map_cons,history] at visible
    obtain ⟨one,tail⟩ := List.cons.inj visible
    have opening : o.opening = take (trace (NativeDirect.segments b.rows)) w.numeric.ledger :=
      congrArg NativeCredentialPrivacy.Visible.opening one
    have eq : stream o = trace (NativeDirect.segments b.rows) := by rw [stream,first.shape]
    exact .cons ⟨by rw [eq,opening],by rw [eq]; exact first.execution.history.segmented.replayed⟩
      (ih tail)

theorem verified (seen : NativePrivateHistory.Linked EdPublic.derive bs xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a) :
    Chain w.numeric.ledger os z.numeric.ledger := by
  have signedOK := report.requests.payment.signed.payment.signed
  obtain ⟨wallet,mem⟩ := List.exists_mem_of_ne_nil plans
    signedOK.payment.history.credentials.portfolio.nonempty
  obtain ⟨_,series⟩ := (signedOK.audits wallet mem).series
  apply chain series.intervals
  rw [NativeCredentialPrivacy.selected]
  exact (NativeRequest.recovered seen codec report.requests.released).1

theorem events_cons (o : Record) (os : List Record) : events (o :: os) = stream o ++ events os := by
  simp [events,NativeSeriesProof.records,trace,stream,List.flatMap_append]

theorem Chain.full (run : Chain l os f) : replay (events os) l = .ok f := by
  induction run with
  | nil => rfl
  | cons first _ ih =>
    rw [events_cons,Iroha.replay_append,first.full]
    exact ih

theorem Chain.locate (run : Chain l os f) (atRecord : os = front ++ o :: back) :
    ∃ u v, replay (events front) l = .ok u ∧ Recorded u o v ∧ replay (events back) v = .ok f := by
  induction front generalizing os l with
  | nil =>
    subst os
    cases run with
    | cons first more => exact ⟨_,_,rfl,first,more.full⟩
  | cons x rest ih =>
    subst os
    cases run with
    | cons first more =>
      obtain ⟨u,v,before,record,after⟩ := ih more rfl
      refine ⟨u,v,?_,record,after⟩
      rw [events_cons,Iroha.replay_append,first.full]
      exact before

theorem Chain.cut (run : Chain l os f) (atRecord : os = front ++ o :: back)
    (split : stream o = pre ++ post) :
    ∃ b, replay (events front ++ pre) l = .ok b ∧ replay (post ++ events back) b = .ok f ∧
      read o pre.length = some (take (stream o) b) := by
  obtain ⟨u,v,left,record,right⟩ := run.locate atRecord
  have ok := record.full
  rw [split,Iroha.replay_append] at ok
  cases hit : replay pre u with
  | error => simp [hit] at ok
  | ok b =>
    have rest : replay post b = .ok v := by simpa only [hit] using ok
    refine ⟨b,?_,?_,answers record.opening split hit⟩
    · rw [Iroha.replay_append,left]; exact hit
    · rw [Iroha.replay_append,rest]; exact right

variable {e : LedgerEvent}

theorem position (whereAt : events os = pre ++ e :: post) :
    ∃ front o back first last,
      os = front ++ o :: back ∧ stream o = first ++ e :: last ∧
      pre = events front ++ first ∧ post = last ++ events back := by
  induction os generalizing pre with
  | nil => simp [events,NativeSeriesProof.records,trace] at whereAt
  | cons a rest ih =>
    rw [events_cons] at whereAt
    rcases List.append_eq_append_iff.mp whereAt with ⟨more,before,after⟩ | ⟨tail,batch,after⟩
    · obtain ⟨l,b,r,x,y,rfl,here,prior,later⟩ := ih after
      exact ⟨a :: l,b,r,x,y,rfl,here,by rw [before,prior,events_cons,List.append_assoc],later⟩
    · cases tail with
      | nil =>
        rw [List.append_nil] at batch
        rw [List.nil_append] at after
        obtain ⟨l,b,r,x,y,rfl,here,prior,later⟩ := ih (pre := []) after.symm
        exact ⟨a :: l,b,r,x,y,rfl,here,
          by rw [events_cons,List.append_assoc,← prior,List.append_nil,batch],later⟩
      | cons x more =>
        rw [List.cons_append,List.cons.injEq] at after
        obtain ⟨rfl,rfl⟩ := after
        exact ⟨[],a,rest,pre,more,rfl,batch,rfl,rfl⟩

def balance (o : Record) (i : Nat) (k : Iroha.AssetKey) :=
  (read o i).bind fun snap => snap.bal.lookup k

theorem lookup {k : Iroha.AssetKey} (answer : read o i = some (take (stream o) l)) :
    balance o i k = if k ∈ Iroha.touchedKeys (stream o) then some (l.bal k) else none := by
  rw [balance,answer,Option.bind_some,take,NativeReadSet.lookup]

def Reveals (os : List Record) (pre : List LedgerEvent) (e : LedgerEvent)
    (post : List LedgerEvent) (l r : Iroha.Ledger) :=
  ∃ front o back first last, os = front ++ o :: back ∧ stream o = first ++ e :: last ∧
    pre = events front ++ first ∧ post = last ++ events back ∧
    read o first.length = some (take (stream o) l) ∧
    read o (first.length + 1) = some (take (stream o) r) ∧
    ∀ k ∈ e.touched, balance o first.length k = some (l.bal k) ∧
      balance o (first.length + 1) k = some (r.bal k)

theorem Chain.reveals {r : Iroha.Ledger} (run : Chain w.numeric.ledger os z.numeric.ledger)
    (whereAt : events os = pre ++ e :: post)
    (left : replay pre w.numeric.ledger = .ok l)
    (right : replay (pre ++ [e]) w.numeric.ledger = .ok r) :
    Reveals os pre e post l r := by
  obtain ⟨early,o,later,x,y,place,here,rfl,rfl⟩ := position whereAt
  obtain ⟨_,leftOK,_,first⟩ := run.cut place here
  obtain ⟨_,rightOK,_,last⟩ := run.cut place (pre := x ++ [e]) (post := y) (by simp [here])
  rw [← List.append_assoc] at rightOK
  rw [List.length_append,List.length_singleton] at last
  cases Except.ok.inj (leftOK.symm.trans left)
  cases Except.ok.inj (rightOK.symm.trans right)
  refine ⟨early,o,later,x,y,place,here,rfl,rfl,first,last,?_⟩
  intro k touched
  have present : k ∈ Iroha.touchedKeys (stream o) :=
    List.mem_flatMap.mpr ⟨e,by simp [here],touched⟩
  rw [lookup first,lookup last,ite_eq_left present,ite_eq_left present]
  exact ⟨rfl,rfl⟩

structure Readings (table : List AssetPath.Rule) (fs : List AssetBinding.Function)
    (d : NativeSeries.Settings n) (plans : List (NativePortfolio.Plan n))
    (s : Ledger.State n) (w : NativeProgram.Store) (bs : List (NativeSeries.Block p n))
    (z : NativeProgram.Store) (os : List Record) (xs : List (PrivateHistory.Observation p)) : Prop where
  records : Chain w.numeric.ledger os z.numeric.ledger
  every : ∀ i pre e post root op u v,
    NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v →
    ∃ l r, NativeOperationStates.Applied d s w bs z pre e post u v l r ∧ Reveals os pre e post l r

theorem visible (seen : NativePrivateHistory.Linked EdPublic.derive bs xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a) :
    Readings table fs d plans s w bs z os xs := by
  have run := verified seen codec report
  refine ⟨run,?_⟩
  intro i pre e post root op u v receipt
  obtain ⟨l,r,posted⟩ := report.states.posted _ _ _ _ _ _ _ _ receipt
  exact ⟨l,r,posted,run.reveals receipt.event.cut posted.before.prior posted.after.prior⟩

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : SignerTimeline.Population} (d : NativeSeries.Settings n)
    (plans : List (NativePortfolio.Plan n)) (s : Ledger.State n) (w : NativeProgram.Store)
    (bs : List (NativeSeries.Block p n)) (z : NativeProgram.Store) (os : List Record)
    (xs : List (PrivateHistory.Observation p)) (a : NativePrivateRelease.Inspection),
    NativePrivateHistory.Linked EdPublic.derive bs xs →
    InlineEnrollment.Provided EdPublic.derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    NativeSeries.Runs d s w bs z →
    NativeRequest.release table fs d plans s w bs xs a = some os →
    NativeSignedOperations.Report entries table fs d plans s w bs z os xs a ∧
      Readings table fs d plans s w bs z os xs

theorem checked (prior : NativeSignedOperations.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs a seen inputs codec initial safe runs ok
  have report := prior d plans s w bs z os xs a seen inputs codec initial safe runs ok
  exact ⟨report,visible seen codec report⟩

end SoraSwap.NativeOperationReadings

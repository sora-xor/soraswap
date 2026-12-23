/- SPDX-License-Identifier: Apache-2.0 -/
import NativeControlLeg
import SoraSwap.ControlFrame

/-!
Pair the payment rows with the original ordered state frames, preserving
writes from calls without transfers. Each external read has one payment
marker. A TWAMM fill has a typed slot-to-name source in that very frame.
-/
namespace SoraSwap.NativeControlJournal
open NativeSeries (Block steps)
open SignerTimeline (Population)
open MultiSigner (ledger)
open NativeStateEvidence (Interval policy install tape Source)
open NativeControl (program Bound Series)
open StateCell (Codec)
open StateCompare (payments)
open StateJournal (Event Image)
open StateHistory (journal committed)
open PaymentControl (Row find)
open PostedHistory (posted)
open AssetIntent (Ticket)
open AssetValues (Value)

variable {n : Nat} {p : Population} {s : Ledger.State n} {b : Block p n} {rows : List (Row n)}
  {x : Interval p n} {ins : List (Interval p n)} {image : Image} {c : Codec}
  {i : Nat} {es : List Event} {label addr : String} {t : Ticket} {v : Value}

def Marker (es : List Event) (i : Nat) (l r : List Event) :=
  es = l ++ .payment :: r ∧ payments l = i

theorem marker (lt : i < payments es) : ∃ l r, Marker es i l r := by
  induction es generalizing i with
  | nil => simp [payments] at lt
  | cons e es ih =>
    by_cases pay : e = .payment
    · subst e
      cases i with
      | zero => exact ⟨[],es,rfl,rfl⟩
      | succ i =>
        obtain ⟨l,r,eq,rank⟩ := ih (i := i) (by simpa [payments] using lt)
        exact ⟨.payment :: l,r,by simp [eq],by simp [payments] at *; assumption⟩
    obtain ⟨l,r,eq,rank⟩ := ih (i := i) (by simpa [payments,pay] using lt)
    exact ⟨e :: l,r,by simp [eq],by simpa [payments,pay] using rank⟩

theorem unique {l r a d : List Event} (first : Marker es i l r) (second : Marker es i a d) :
    l = a ∧ r = d := by
  have ranks := first.2.trans second.2.symm
  have same := first.1.symm.trans second.1
  rcases List.append_eq_append_iff.mp same with ⟨extra,h,more⟩ | ⟨extra,h,more⟩
  · cases extra with
    | nil => simp_all
    | cons e rest =>
      simp only [List.cons_append,List.cons.injEq] at more
      simp [h,more.1.symm,payments] at ranks
  · cases extra with
    | nil => simp_all
    | cons e rest =>
      simp only [List.cons_append,List.cons.injEq] at more
      simp [h,more.1,payments] at ranks

def OrderSource (c : Codec) (image : Image) (x : Interval p n) (s : Ledger.State n) (t : Ticket)
    (i : Nat) (v : Value) :=
  ∃ (tick : SourceBatch.Tick n) (k : TwammTick.Projection.Pick),
    NativeControl.ticks s (install c x) t = some tick
    ∧ v = .integer k.slot ∧ tick.manager.identify (tick.manager.name k.id) = some k.id ∧
    Source c image x t t.address ⟨i - i % 4,"TwammOrderBySlot",some (.integer k.slot)⟩
      (some (.name (tick.manager.name k.id)))

theorem order {z : Row n} (state : NativeStateEvidence.Bound c s image x)
    (controls : Bound s (install c x) rows)
    (found : find rows t = some z) (lt : i < z.size) (eq : z.data.get "scan.twamm_slot" i = some v) :
    OrderSource c image x s t i v := by
  obtain ⟨ticket,before,call,after,_,pr⟩ := controls.certified.source _ _ found
  subst t
  have mem := ((PaymentControl.find_iff controls.certified.unique).mp found).1
  obtain ⟨_,_,_,_,_,_,_,size,_⟩ := id pr
  rw [size] at lt
  have why := NativeControlLeg.explained pr (List.getElem?_eq_getElem lt) controls.orders mem
  have nonempty : z.data ≠ {} := by
    intro blank
    rw [blank] at eq
    contradiction
  generalize (install c x).scope.window = window at pr why
  cases window <;> simp only [NativeControlLeg.Explained] at why
  case twamm manager initial _ _ =>
    rcases why with empty | ⟨u,k,_,scheduled,pick,bound⟩
    · exact (nonempty empty.1).elim
    have val : z.data.get "scan.twamm_slot" i = some (.integer k.slot) := by
      simp [PaymentControl.Data.get,pick]
    refine ⟨⟨manager,u⟩,k,?_,Option.some.inj (eq.symm.trans val),bound.identified,?_⟩
    · rw [controls.scheduler,PaymentControl.ticks,found]; exact scheduled.witness
    exact state.cells _ _ _ _ _ _ bound.cell
  case sales =>
    rw [why] at eq
    split at eq <;> contradiction
  case escrow =>
    rcases why with no | ⟨_,_,_,_,_,yes⟩
    · exact (nonempty no.1).elim
    rw [yes] at eq
    contradiction
  case perps =>
    obtain ⟨a,_,_,_,_,_,ticket,_,built⟩ := pr
    simp only [program,ProductControl.perps] at built
    obtain ⟨actor,_,run⟩ := Option.bind_eq_some_iff.mp built
    split at run
    · unfold ProductControl.scanData at run
      dsimp only at run
      split at run
      · rw [← Option.some.inj run] at eq
        contradiction
      · contradiction
    split at run
    · split at run
      · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp run
        unfold ProductControl.scanData at ok
        dsimp only at ok
        split at ok
        · rw [← Option.some.inj ok] at eq
          contradiction
        · contradiction
      · contradiction
    exact (nonempty (Option.some.inj run.symm)).elim
  all_goals exact (nonempty why).elim

structure Traced (c : Codec) (image : Image) (x : Interval p n) (s : Ledger.State n)
    (rows : List (Row n)) : Prop where
  controls : Bound s (install c x) rows
  ordered : rows.map (fun row => (row.ticket,row.size)) =
    (ControlFrame.paid x.frames).map (fun f => (f.ticket,payments f.events))
  selected : ∀ t addr label i v, StateReading.external label = true →
    (install c x).scope.resolve.storage.observed t addr label i = some v →
    t.address = addr ∧ ∃ (j : Nat) (z : Row n) (f : StateReading.Frame) (l r : List Event),
      rows[j]? = some z ∧ (ControlFrame.paid x.frames)[j]? = some f ∧
      z.ticket = t ∧ f.ticket = t ∧ z.size = payments f.events ∧ i < z.size ∧
      z.data.get label i = some v ∧ Marker f.events i l r ∧
      (∀ a b, Marker f.events i a b → l = a ∧ r = b) ∧
      (label = "scan.twamm_slot" → OrderSource c image x s t i v)

theorem traced (state : NativeStateEvidence.Bound c s image x)
    (controls : Bound s (install c x) rows) : Traced c image x s rows := by
  have approvals := NativeControl.approvals (policy s (install c x)) (install c x).scope.window
  have batches := (StateHistory.ordered s x.original.steps).symm
  refine ⟨controls,ControlFrame.ordered controls.accepted approvals batches state.approved,?_⟩
  intro t addr label i v ext ok
  rw [controls.clockAndScan _ _ _ _ ext] at ok
  split at ok
  · rename_i same
    obtain ⟨z,found,lt,eq⟩ := PaymentControl.read_iff.mp ok
    obtain ⟨mem,ticket⟩ := (PaymentControl.find_iff controls.certified.unique).mp found
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨f,paid,who,len⟩ := ControlFrame.atIndex controls.accepted approvals batches
      state.approved hit
    obtain ⟨l,r,mark⟩ := marker (len ▸ lt : i < payments f.events)
    refine ⟨same,j,z,f,l,r,hit,paid,ticket,who.symm.trans ticket,len,lt,eq,mark,
      fun _ _ other => unique mark other,?_⟩
    rintro rfl
    exact order state controls found lt eq
  · contradiction

def History (c : Codec) (s : Ledger.State n) (image : Image) (ins : List (Interval p n)) :=
  ∀ left x right, ins = left ++ x :: right →
    ∃ rows, Traced c ((journal (tape left)).foldl StateJournal.apply image) x
      (ledger s (steps (left.map Interval.original))) rows

theorem history (state : NativeStateEvidence.BoundSeries c s image ins)
    (controls : Series s (ins.map (install c))) : History c s image ins := by
  intro left x right split
  have cut : ins.map (install c) = left.map (install c) ++ install c x :: right.map (install c) := by
    rw [split,List.map_append,List.map_cons]
  obtain ⟨rows,bound⟩ := controls _ _ _ cut
  have same : steps (left.map (install c)) = steps (left.map Interval.original) := by
    simp only [steps,List.flatMap_map]
    rfl
  rw [same] at bound
  exact ⟨rows,traced (state _ _ _ split) bound⟩

end SoraSwap.NativeControlJournal

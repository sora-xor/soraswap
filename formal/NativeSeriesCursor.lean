/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSeriesProof

/-!
Resume a series with no earlier receipt, contract resolution callbacks,
price books or signer profiles. The cursor is private. It includes the
request identities, messages and verification keys needed to compare
new inputs with earlier releases and charges.
-/
namespace SoraSwap.NativeSeriesCursor
open CanonicalRequest (Request)
open NativeSeries (Packet Settings audit collect capacity review)
open NativeCompact (Record)
open SharedStream (Summary merge check)
open AssetPath (Rule)
open AssetAccess (Entry)

structure Cursor where
  signatures : Summary
  requests : List Request

variable {n : Nat} {table : List Rule} {fs : List AssetBinding.Function} {d : Settings n}
  {entries : List Entry} {ps qs : List (Packet n)} {maximum : Nat}

def empty : Cursor := ⟨SharedStream.empty,[]⟩

def remember (ps : List (Packet n)) : Cursor :=
  ⟨collect ps,(ps.flatMap Packet.requests).eraseDups⟩

def add (s : Cursor) (x : Packet n) : Cursor :=
  ⟨merge s.signatures x.summary,s.requests ++ (x.requests.removeAll s.requests).eraseDups⟩

theorem add_eq (ps : List (Packet n)) (x : Packet n) :
    add (remember ps) x = remember (ps ++ [x]) := by
  have drop (xs ys : List Request) : xs.removeAll ys.eraseDups = xs.removeAll ys := by
    unfold List.removeAll
    apply List.filter_congr
    intro a _
    simp
  simp only [add,remember,collect,List.map_append,List.map_cons,List.map_nil,SharedStream.combine_append,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,drop]
  rw [List.eraseDups_append,show SharedStream.combine [x.summary] = x.summary from
    SharedStream.empty_merge _]

theorem distinct (ps : List (Packet n)) : (remember ps).requests.Nodup :=
  SharedBudget.distinct _

def fits (d : Settings n) (maximum : Nat) (s : Cursor) :=
  check s.signatures && decide ((s.requests.map d.wallet.amount).sum ≤ maximum)

theorem fits_iff (ps : List (Packet n)) :
    fits d maximum (remember ps) = true ↔
      check (collect ps) = true ∧ capacity d ps ≤ maximum := by
  rw [fits,Bool.and_eq_true]
  exact and_congr Iff.rfl ⟨of_decide_eq_true,decide_eq_true⟩

theorem before (ok : fits d maximum (remember (ps ++ qs)) = true) :
    fits d maximum (remember ps) = true := by
  obtain ⟨guard,le⟩ := (fits_iff _).mp ok
  rw [collect,List.map_append,SharedStream.combine_append,SharedStream.check_merge] at guard
  refine (fits_iff _).mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1,?_⟩
  rw [capacity,List.flatMap_append] at le
  exact Nat.le_trans (SharedBudget.monotone _ (List.subset_append_left ..)) le

/-- Each successful step emits exactly one record. Both outputs are
    provisional until the end of the complete observed history. -/
def advance (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (s : Cursor) (x : Packet n) : Option (Cursor × Record) :=
  let next := add s x
  if fits d maximum next then (review table fs d x).map fun out => (next,out)
  else none

/-- Collect emitted records for the equivalence proof. The step itself
    never reads any previously emitted record. -/
def extend (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (prior : Option (Cursor × List Record)) (x : Packet n) :=
  prior.bind fun (s,os) =>
    (advance table fs d maximum s x).map fun (next,out) => (next,os ++ [out])

def saved (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  (audit table fs d maximum ps).map fun os => (remember ps,os)

theorem saved_eq (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :
    saved table fs d maximum ps =
      if fits d maximum (remember ps) then
        (ps.mapM (review table fs d)).map fun os => (remember ps,os)
      else none := by
  rw [saved,audit]
  simp only [fits_iff,Bool.and_eq_true,decide_eq_true_eq]
  split <;> rfl

theorem push (x : Packet n) :
    extend table fs d maximum (saved table fs d maximum ps) x =
      saved table fs d maximum (ps ++ [x]) := by
  rw [saved_eq,saved_eq,List.mapM_append]
  by_cases good : fits d maximum (remember ps) = true
  · rw [ite_eq_left good]
    cases old : ps.mapM (review table fs d) with
    | none => split <;> rfl
    | some records =>
      change (advance table fs d maximum (remember ps) x).map _ = _
      rw [advance]
      dsimp only
      rw [add_eq]
      split
      · cases h : review table fs d x <;> simp [h]
      · rfl
  · have no : ¬ fits d maximum (remember (ps ++ [x])) = true := fun h => good (before h)
    rw [ite_eq_right good,ite_eq_right no]
    rfl

/-- Prior packet fields beyond the cursor can be discarded for all
    future checks, including those that retrospectively refuse a debit. -/
theorem resume (ps qs : List (Packet n)) :
    qs.foldl (extend table fs d maximum) (saved table fs d maximum ps) =
      saved table fs d maximum (ps ++ qs) := by
  induction qs generalizing ps with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    rw [List.foldl_cons,push,ih,List.append_assoc,List.singleton_append]

def run (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  ps.foldl (extend table fs d maximum) (some (empty,[]))

theorem run_eq (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :
    run table fs d maximum ps = saved table fs d maximum ps := by
  have ok : saved table fs d maximum [] = some (empty,[]) := by
    rw [saved_eq,ite_eq_left ((fits_iff _).mpr ⟨rfl,Nat.zero_le _⟩)]
    rfl
  rw [run,← ok,resume,List.nil_append]

def continueWith (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (s : Cursor) (qs : List (Packet n)) :=
  qs.foldl (extend table fs d maximum) (some (s,[]))

private theorem prepend (os : List Record) (qs : List (Packet n))
    (start : Option (Cursor × List Record)) :
    let keep := fun pair : Cursor × List Record => (pair.1,os ++ pair.2)
    qs.foldl (extend table fs d maximum) (start.map keep) =
      (qs.foldl (extend table fs d maximum) start).map keep := by
  induction qs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    dsimp only
    rw [List.foldl_cons,List.foldl_cons,← ih]
    apply congrArg (fun init => xs.foldl (extend table fs d maximum) init)
    cases start with
    | none => rfl
    | some pair =>
      obtain ⟨s,records⟩ := pair
      simp [extend,Option.map_map,Function.comp_def,List.append_assoc]

theorem resumed {os : List Record} (accepted : audit table fs d maximum ps = some os) :
    saved table fs d maximum (ps ++ qs) =
      (continueWith table fs d maximum (remember ps) qs).map
        (fun pair => (pair.1,os ++ pair.2)) := by
  rw [← resume,continueWith,← prepend,saved,accepted]
  simp only [Option.map_some,List.append_nil]

theorem refusal (failed : run table fs d maximum ps = none) :
    run table fs d maximum (ps ++ qs) = none := by
  rw [run_eq] at failed
  rw [run_eq,← resume,failed]
  induction qs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- Different earlier histories with equal cursors agree on acceptance
    for arbitrary continuations. Their old output records can differ. -/
theorem independent {as bs : List (Packet n)} {left right : List Record}
    (a : audit table fs d maximum as = some left) (b : audit table fs d maximum bs = some right)
    (same : remember as = remember bs) :
    (audit table fs d maximum (as ++ qs)).isSome = (audit table fs d maximum (bs ++ qs)).isSome := by
  have eq : (saved table fs d maximum (as ++ qs)).isSome =
      (saved table fs d maximum (bs ++ qs)).isSome := by
    rw [resumed a,resumed b,same]
    simp
  simpa [saved] using eq

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : SignerTimeline.Population} (d : Settings n) (s : Ledger.State n)
    (w : NativeProgram.Store) (bs : List (NativeSeries.Block p n)) (z : NativeProgram.Store)
    (os : List Record) (maximum : Nat) (cursor : Cursor),
    SharedSafety.Coherent (MultiSigner.events (NativeSeries.steps bs)) → (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    NativeSeries.Runs d s w bs z →
    run table fs d maximum (NativeSeries.packets table d s w bs) = some (cursor,os) →
    cursor.signatures = SharedStream.actual s (NativeSeries.steps bs) ∧
    cursor.requests = (NativeSeries.requests bs).eraseDups ∧
    NativeSeriesProof.Report entries table fs d s w bs z os maximum

theorem verified (full : NativeSeriesProof.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d s w bs z os maximum cursor directory codec initial safe observed ok
  rw [run_eq,saved,Option.map_eq_some_iff] at ok
  obtain ⟨records,pass,eq⟩ := ok
  cases eq
  refine ⟨NativeSeries.collected ..,?_,full d s w bs z os maximum directory codec initial safe observed pass⟩
  exact congrArg List.eraseDups (NativeSeries.request_list ..)

end SoraSwap.NativeSeriesCursor

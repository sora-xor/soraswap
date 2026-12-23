/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsStream

/-!
Series settlement at the authenticated oracle boundary. The host resolves
the series and checks the oracle and Entry permission. One publication fixes
the final packet for every live position of that series. Each position
retains its own mark history. The transition itself moves no assets.
-/
namespace SoraSwap.OptionsFinish

open OptionsStream (Frame)
open OptionsPosted (Manager Round Feed Current)
open OptionsCustody.Projection (Ticket put)
open OptionsExercise.Projection (Context Packet Row start visit fresh valid publish)
open OptionsExercise (Log History)
open OptionsMark (Matches)

structure Final (m : Nat) where
  series : Fin m
  result : OptionsExercise.Projection.Final
  slot : Int
  hash : Int
  now : Nat

variable {n m p : Nat} {u v : Frame n m p} {a : Final m}
  {j : Fin m} {k : Fin p} {pos : Ticket n m} {f : Feed n}

def Final.packet (a : Final m) : Packet := ⟨a.slot,a.hash,.final a.result⟩

def Final.kind (a : Final m) : Nat :=
  match a.result with
  | .shout _ => 1
  | .outperformance .. => 2

def context (mgr : Manager n m p) (a : Final m) : Context n :=
  ⟨mgr.oracle,mgr.oracle,true,false,a.now,mgr.stale⟩

def live (u : Frame n m p) (a : Final m) (k : Fin p) : Bool :=
  (u.book.cash.book.positions k).any fun x => decide (x.closed = false ∧ x.series = a.series)

/-- Check publication even when there are no open positions. Its status
    and replay slot are the shared series fields. -/
def check (u : Frame n m p) (a : Final m) : Bool :=
  let w := u.book.rounds a.series
  let row : Row := ⟨w.series.status,w.oracleSlot,w.result,none,0⟩
  decide (u.manager.opening ≤ u.book.slot ∧ u.book.slot ≤ a.now ∧ w.series.kind = a.kind ∧
    w.oracleSlot = w.previous ∧ w.result = none) &&
    (publish w.terms (context u.manager a) row a.packet).isSome &&
    (List.finRange p).all (fun k => decide (live u a k = true → Matches u.manager w (u.manager.feed k)))

structure Admitted (u : Frame n m p) (a : Final m) : Prop where
  opening : u.manager.opening ≤ u.book.slot
  clock : u.book.slot ≤ a.now
  kind : (u.book.rounds a.series).series.kind = a.kind
  previous : (u.book.rounds a.series).oracleSlot = (u.book.rounds a.series).previous
  pending : (u.book.rounds a.series).result = none
  hash : 0 < a.hash
  age : fresh (context u.manager a) a.slot = true
  expiry : (u.book.rounds a.series).terms.expiry ≤ a.now
  status : (u.book.rounds a.series).series.status = 1 ∨ (u.book.rounds a.series).series.status = 2
  value : valid (u.book.rounds a.series).terms a.result = true
  replay : (u.book.rounds a.series).oracleSlot < a.slot
  current : ∀ k, live u a k = true →
    Matches u.manager (u.book.rounds a.series) (u.manager.feed k)

theorem admitted (pass : check u a = true) : Admitted u a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  obtain ⟨⟨⟨opening,clock,kind,previous,pending⟩,published⟩,all⟩ := pass
  obtain ⟨row,hit⟩ := Option.isSome_iff_exists.mp published
  simp [publish,Final.packet,context] at hit
  obtain ⟨⟨hash,age⟩,⟨expiry,status,value,replay⟩,_⟩ := hit
  exact ⟨opening,clock,kind,previous,pending,hash,age,expiry,status,value,replay,
    fun k => all k (List.mem_finRange k)⟩

def oldLog (u : Frame n m p) (k : Fin p) : Log n :=
  ((u.manager.feed k).map Feed.log).getD []

def prior (u : Frame n m p) (a : Final m) (k : Fin p) : Row :=
  let w := u.book.rounds a.series
  let initial := start w.previous
  ((u.manager.feed k).map Feed.row).getD
    (if w.series.status = 2 then visit w.terms a.now initial else initial)

theorem earlier (h : Admitted u a) (hit : live u a k = true) :
    let w := u.book.rounds a.series
    let row := prior u a k
    History w.terms w.previous a.now (oldLog u k) row ∧
    row.status = w.series.status ∧ row.seriesSlot = w.oracleSlot ∧
    row.floor = ((u.manager.feed k).map (fun old => old.row.floor)).getD 0 ∧
    row.last = (u.manager.feed k).bind (fun old => old.row.last) := by
  simp only [oldLog,prior]
  cases seen : u.manager.feed k with
  | none =>
    rcases h.status with first | second
    · simp only [first,Option.map_none,Option.getD_none]
      exact ⟨.initial _,rfl,h.previous.symm,rfl,rfl⟩
    · simp only [second,ite_true,Option.map_none,Option.getD_none]
      refine ⟨.tick (.initial _),?_⟩
      simp [visit,start,h.expiry,h.previous]
  | some old =>
    have ready := h.current k hit
    rw [seen] at ready
    change Current u.manager (u.book.rounds a.series) old at ready
    simp only [Option.map_some,Option.getD_some,Option.bind_some]
    refine ⟨?_,ready.2.2.2.1,ready.2.2.2.2.1,trivial,trivial⟩
    rw [← ready.2.1,← ready.2.2.1]
    exact .later old.evidence (Nat.le_trans ready.1 (Nat.le_trans h.opening h.clock))

def sealedRow (row : Row) (a : Final m) : Row :=
  {row with status := 3, seriesSlot := a.slot, result := some a.packet}

theorem publication (h : Admitted u a) (row : Row)
    (status : row.status = (u.book.rounds a.series).series.status)
    (slot : row.seriesSlot = (u.book.rounds a.series).oracleSlot) :
    publish (u.book.rounds a.series).terms (context u.manager a) row a.packet =
      some (sealedRow row a) := by
  have age := h.age
  simp [publish,Final.packet,context,h.hash,status,slot,h.status,h.value,h.replay,h.expiry,
    sealedRow] at age ⊢
  exact age

theorem published (h : Admitted u a) (hit : live u a k = true) :
    publish (u.book.rounds a.series).terms (context u.manager a) (prior u a k) a.packet =
      some (sealedRow (prior u a k) a) := by
  obtain ⟨_,status,slot,_⟩ := earlier h hit
  exact publication h _ status slot

def install (u : Frame n m p) (a : Final m) (h : Admitted u a) (k : Fin p)
    (hit : live u a k = true) : Feed n :=
  let w := u.book.rounds a.series
  ⟨w.terms,w.previous,a.now,(context u.manager a,a.packet) :: oldLog u k,
    sealedRow (prior u a k) a,.update (earlier h hit).1 (published h hit)⟩

def close (w : Round) (a : Final m) : Round :=
  {w with series := {w.series with status := 3}, oracleSlot := a.slot, result := some a.packet}

def write (u : Frame n m p) (a : Final m) (h : Admitted u a) : Frame n m p :=
  let feeds := fun k =>
    if hit : live u a k = true then some (install u a h k hit) else u.manager.feed k
  let rounds := put u.book.rounds a.series (close (u.book.rounds a.series) a)
  ⟨{u.manager with opening := a.now, feed := feeds},{u.book with slot := a.now, rounds := rounds}⟩

def update (u : Frame n m p) (a : Final m) : Option (Frame n m p) :=
  if pass : check u a = true then some (write u a (admitted pass)) else none

theorem result (ok : update u a = some v) : ∃ h, v = write u a h := by
  unfold update at ok
  split at ok
  · exact ⟨_,(Option.some.inj ok).symm⟩
  · contradiction

theorem updated (ok : update u a = some v) :
    u.book.slot ≤ a.now ∧ v.book.slot = a.now ∧
    v.manager = {u.manager with opening := a.now, feed := v.manager.feed} ∧
    v.book.cash = u.book.cash ∧ v.book.next = u.book.next := by
  obtain ⟨h,rfl⟩ := result ok
  exact ⟨h.clock,rfl,rfl,rfl,rfl⟩

theorem fixed (ok : update u a = some v) (j : Fin m) :
    (v.book.rounds j).terms = (u.book.rounds j).terms ∧
    (v.book.rounds j).previous = (u.book.rounds j).previous := by
  obtain ⟨h,rfl⟩ := result ok
  dsimp only [write,put]
  split
  · rename_i eq
    subst j
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem finished (ok : update u a = some v) :
    Admitted u a ∧ (v.book.rounds a.series).series.status = 3 ∧
    (v.book.rounds a.series).oracleSlot = a.slot ∧
    (v.book.rounds a.series).result = some a.packet := by
  obtain ⟨h,rfl⟩ := result ok
  simp [write,put,close,h]

theorem other (ok : update u a = some v) (away : j ≠ a.series) :
    v.book.rounds j = u.book.rounds j := by
  obtain ⟨_,rfl⟩ := result ok
  simp [write,put,away]

theorem unchanged (ok : update u a = some v) (outside : live u a k = false) :
    v.manager.feed k = u.manager.feed k := by
  obtain ⟨_,rfl⟩ := result ok
  simp [write,outside]

theorem installed (ok : update u a = some v) (seen : u.book.cash.book.positions k = some pos)
    (active : pos.closed = false) (same : pos.series = a.series) :
    ∃ f, v.manager.feed k = some f ∧ Current v.manager (v.book.rounds a.series) f ∧
      f.row.result = some a.packet ∧
      f.log = (context u.manager a,a.packet) :: ((u.manager.feed k).map Feed.log).getD [] ∧
      f.row.floor = ((u.manager.feed k).map (fun old => old.row.floor)).getD 0 := by
  obtain ⟨h,rfl⟩ := result ok
  have hit : live u a k = true := by simp [live,seen,active,same]
  refine ⟨install u a h k hit,?_,?_,rfl,rfl,(earlier h hit).2.2.2.1⟩
  · simp [write,hit]
  · simp only [write,put,ite_true]
    exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl,rfl⟩

theorem accepted : (update u a).isSome = true ↔ Admitted u a := by
  constructor
  · intro ok
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
    exact (finished hit).1
  · intro h
    have pass : check u a = true := by
      simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine ⟨⟨⟨h.opening,h.clock,h.kind,h.previous,h.pending⟩,?_⟩,fun k _ => h.current k⟩
      exact Option.isSome_iff_exists.mpr ⟨_,publication h _ rfl rfl⟩
    simp [update,pass]

theorem evidence (ok : update u a = some v) (hit : live u a k = true) :
    let w := u.book.rounds a.series
    ∃ g, v.manager.feed k = some g ∧
      publish w.terms (context u.manager a) (prior u a k) a.packet = some g.row ∧
      History w.terms w.previous a.now g.log g.row ∧
      OptionsExercise.Published w.terms w.previous a.now g.log a.packet ∧
      g.row.last = (u.manager.feed k).bind (fun old => old.row.last) := by
  obtain ⟨h,rfl⟩ := result ok
  have before := earlier h hit
  have pub := published h hit
  refine ⟨install u a h k hit,?_,pub,.update before.1 pub,
    ⟨context u.manager a,List.mem_cons_self,?_⟩,before.2.2.2.2⟩
  · simp [write,hit]
  · exact OptionsExercise.admitted pub (OptionsExercise.evidence before.1).replay

theorem retained (ok : update u a = some v) (seen : u.manager.feed k = some f) :
    ∃ g, v.manager.feed k = some g ∧ List.IsSuffix f.log g.log ∧
      f.row.floor = g.row.floor ∧ f.row.last = g.row.last := by
  cases hit : live u a k with
  | false => exact ⟨f,(unchanged ok hit).trans seen,⟨[],rfl⟩,rfl,rfl⟩
  | true =>
    obtain ⟨h,rfl⟩ := result ok
    obtain ⟨_,_,_,floor,last⟩ := earlier h hit
    rw [seen,Option.map_some,Option.getD_some] at floor
    rw [seen,Option.bind_some] at last
    refine ⟨install u a h k hit,?_,⟨[(context u.manager a,a.packet)],?_⟩,floor.symm,last.symm⟩
    · simp [write,hit]
    · change _ = (context u.manager a,a.packet) :: oldLog u k
      rw [oldLog,seen]
      rfl

theorem no_replay {b : Final m} (ok : update u a = some v) (same : b.series = a.series) :
    update v b = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro next again
  have pending := (finished again).1.pending
  rw [same,(finished ok).2.2.2] at pending
  contradiction

theorem stale (replay : a.slot ≤ (u.book.rounds a.series).oracleSlot) : update u a = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  exact fun _ ok => Int.not_lt_of_ge replay (finished ok).1.replay

end SoraSwap.OptionsFinish

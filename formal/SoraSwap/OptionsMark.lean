/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsNotices

/-!
Publication between signed options intervals. The host authenticates the
configured oracle and the Entry grant and resolves the position key. A
positive attestation is the contract's check on the supplied hash. A new
feed begins at the round's saved replay floor.
-/
namespace SoraSwap.OptionsMark

open OptionsPosted (Manager State Round Feed Current)
open OptionsCustody.Projection (Ticket put)
open OptionsExercise.Projection (Context Packet Row start publish post lastSlot)
open OptionsExercise (History Accepted)

structure Mark (p : Nat) where
  key : Fin p
  level : Int
  slot : Int
  hash : Int
  now : Nat

variable {n m p : Nat} {mgr next : Manager n m p} {s : State n m p}
  {a : Mark p} {w : Round} {k : Fin p} {f : Feed n}

def Mark.packet (a : Mark p) : Packet := ⟨a.slot,a.hash,.mark a.level⟩

def context (mgr : Manager n m p) (a : Mark p) : Context n :=
  ⟨mgr.oracle,mgr.oracle,true,false,a.now,mgr.stale⟩

def prior (mgr : Manager n m p) (w : Round) (a : Mark p) : Feed n :=
  (mgr.feed a.key).getD ⟨w.terms,w.previous,mgr.opening,[],start w.previous,.initial mgr.opening⟩

def Matches (mgr : Manager n m p) (w : Round) : Option (Feed n) → Prop
  | none => True
  | some feed => Current mgr w feed

instance (mgr : Manager n m p) (w : Round) (feed : Option (Feed n)) :
    Decidable (Matches mgr w feed) := by cases feed <;> unfold Matches <;> infer_instance

theorem earlier (clock : mgr.opening ≤ a.now) (ok : Matches mgr w (mgr.feed a.key)) :
    History w.terms w.previous a.now (prior mgr w a).log (prior mgr w a).row := by
  unfold prior
  cases hit : mgr.feed a.key with
  | none => exact .later (.initial mgr.opening) clock
  | some old =>
    rw [hit] at ok
    change Current mgr w old at ok
    simp only [Option.getD_some]
    rw [← ok.2.1,← ok.2.2.1]
    exact .later old.evidence (Nat.le_trans ok.1 clock)

def update (mgr : Manager n m p) (s : State n m p) (a : Mark p) : Option (Manager n m p) := do
  let pos ← s.cash.book.positions a.key
  let w := s.rounds pos.series
  let old := prior mgr w a
  if ok : mgr.opening ≤ s.slot ∧ s.slot ≤ a.now ∧ Matches mgr w (mgr.feed a.key) then
    let ctx := context mgr a
    let ⟨row,hit⟩ ← (post w.terms ctx old.row (some pos) a.packet).attach
    let before := earlier (Nat.le_trans ok.1 ok.2.1) ok.2.2
    let feed : Feed n := ⟨w.terms,w.previous,a.now,(ctx,a.packet) :: old.log,row,
      .update before (OptionsExercise.posted hit).1⟩
    return {mgr with opening := a.now, feed := put mgr.feed a.key (some feed)}
  else none

def stamped (row : Row) (a : Mark p) : Row :=
  {row with floor := max row.floor a.level.toNat, last := some a.packet}

theorem marked {old row : Row}
    (ok : publish w.terms (context mgr a) old a.packet = some row) :
    lastSlot old < a.slot ∧ row = stamped old a := by
  unfold publish at ok
  split at ok
  · change (if w.terms.kind = .shout ∧ a.now < w.terms.expiry ∧ a.level ≥ 0 ∧
        a.slot > lastSlot old then some (stamped old a) else none) = some row at ok
    split at ok
    · rename_i good
      exact ⟨good.2.2.2,(Option.some.inj ok).symm⟩
    · contradiction
  · contradiction

structure Record (mgr : Manager n m p) (s : State n m p) (a : Mark p) (next : Manager n m p)
    (pos : Ticket n m) (f : Feed n) : Prop where
  opening : mgr.opening ≤ s.slot
  clock : s.slot ≤ a.now
  position : s.cash.book.positions a.key = some pos
  live : pos.closed = false
  aligned : Matches mgr (s.rounds pos.series) (mgr.feed a.key)
  posted : post (s.rounds pos.series).terms (context mgr a)
    (prior mgr (s.rounds pos.series) a).row (some pos) a.packet = some f.row
  admitted : Accepted (s.rounds pos.series).terms (s.rounds pos.series).previous a.now
    (context mgr a) a.packet
  slot : lastSlot (prior mgr (s.rounds pos.series) a).row < a.slot
  terms : f.terms = (s.rounds pos.series).terms
  previous : f.previous = (s.rounds pos.series).previous
  atSlot : f.atSlot = a.now
  log : f.log = (context mgr a,a.packet) :: (prior mgr (s.rounds pos.series) a).log
  row : f.row = stamped (prior mgr (s.rounds pos.series) a).row a
  feed : next.feed a.key = some f
  result : next = {mgr with opening := a.now, feed := put mgr.feed a.key (some f)}

theorem recorded (ok : update mgr s a = some next) :
    ∃ pos f, Record mgr s a next pos f := by
  obtain ⟨pos,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at rest
  split at rest
  · rename_i checks
    obtain ⟨⟨row,posted⟩,_,result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    obtain ⟨pub,seen⟩ := OptionsExercise.posted posted
    obtain ⟨_,same,live⟩ := seen a.level rfl
    cases same
    have before := earlier (Nat.le_trans checks.1 checks.2.1) checks.2.2
    have good := OptionsExercise.admitted pub (OptionsExercise.evidence before).replay
    obtain ⟨slot,shape⟩ := marked pub
    refine ⟨pos,⟨_,_,_,_,row,.update before pub⟩,checks.1,checks.2.1,hit,live,checks.2.2,
      posted,good,slot,rfl,rfl,rfl,rfl,shape,?_,rfl⟩
    simp [put]
    rfl
  · contradiction

theorem updated (ok : update mgr s a = some next) :
    s.slot ≤ a.now ∧ next.opening = a.now ∧ next.config = mgr.config ∧ next.scale = mgr.scale := by
  obtain ⟨_,_,h⟩ := recorded ok
  rw [h.result]
  exact ⟨h.clock,rfl,rfl,rfl⟩

theorem stable (ok : update mgr s a = some next) :
    next = {mgr with opening := a.now, feed := next.feed} := by
  obtain ⟨_,_,h⟩ := recorded ok
  rw [h.result]

theorem other (ok : update mgr s a = some next) (away : k ≠ a.key) :
    next.feed k = mgr.feed k := by
  obtain ⟨_,_,h⟩ := recorded ok
  rw [h.result]
  simp [put,away]

theorem controls (ok : update mgr s a = some next) :
    next.position = mgr.position ∧ next.positionId = mgr.positionId ∧
    next.series = mgr.series ∧ next.seriesId = mgr.seriesId ∧
    next.oracle = mgr.oracle ∧ next.stale = mgr.stale ∧ next.now = mgr.now ∧
    next.address = mgr.address ∧ next.admin = mgr.admin ∧ next.assetOps = mgr.assetOps := by
  rw [stable ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fresh (ok : update mgr s a = some next) :
    0 < a.hash ∧ 0 ≤ a.slot ∧ a.slot ≤ a.now ∧ (a.now : Int) - a.slot ≤ mgr.stale ∧
    0 ≤ a.level ∧ ∃ pos, s.cash.book.positions a.key = some pos ∧ pos.closed = false ∧
      (s.rounds pos.series).terms.kind = .shout ∧ a.now < (s.rounds pos.series).terms.expiry := by
  obtain ⟨pos,_,h⟩ := recorded ok
  obtain ⟨_,_,_,positive,lower,upper,age,kind,expiry,level⟩ := h.admitted
  exact ⟨positive,lower,upper,age,level,pos,h.position,h.live,kind,expiry⟩

/-- A new feed agrees with an initialized round. If a feed already
    exists, publication itself checked the current round. -/
theorem Record.current {pos : Ticket n m} (h : Record mgr s a next pos f)
    (initial : mgr.feed a.key = none →
      let w := s.rounds pos.series
      w.series.status = 1 ∧ w.oracleSlot = w.previous ∧ w.result = none) :
    Current next (s.rounds pos.series) f := by
  refine ⟨by rw [h.atSlot,h.result]; exact Nat.le_refl _,h.terms,h.previous,?_⟩
  rw [h.row,prior]
  cases hit : mgr.feed a.key with
  | none =>
    obtain ⟨live,floor,noResult⟩ := initial hit
    exact ⟨live.symm,floor.symm,noResult.symm⟩
  | some old =>
    have ready := h.aligned
    rw [hit] at ready
    change Current mgr (s.rounds pos.series) old at ready
    exact ready.2.2.2

theorem extended (ok : update mgr s a = some next) (seen : mgr.feed a.key = some f) :
    ∃ pos g, Record mgr s a next pos g ∧ Current mgr (s.rounds pos.series) f ∧
      Current next (s.rounds pos.series) g ∧ g.log = (context mgr a,a.packet) :: f.log ∧
      lastSlot f.row < a.slot ∧ g.row.last = some a.packet ∧
      g.row.floor = max f.row.floor a.level.toNat ∧ f.row.floor ≤ g.row.floor := by
  obtain ⟨pos,g,h⟩ := recorded ok
  have old := h.aligned
  rw [seen] at old
  have log := h.log
  have slot := h.slot
  have row := h.row
  rw [prior,seen,Option.getD_some] at log slot row
  refine ⟨pos,g,h,old,h.current (by simp [seen]),log,slot,?_,?_,?_⟩
  · rw [row]; rfl
  · rw [row]; rfl
  · rw [row]; exact Nat.le_max_left _ _

theorem no_replay {u : State n m p} {b : Mark p} (ok : update mgr s a = some next)
    (same : b.key = a.key) (stale : b.slot ≤ a.slot) : update next u b = none := by
  cases bad : update next u b with
  | none => rfl
  | some later =>
    obtain ⟨_,f,h⟩ := recorded ok
    have seen : next.feed b.key = some f := by rw [same,h.feed]
    obtain ⟨_,_,_,_,_,_,slot,_⟩ := extended bad seen
    rw [h.row] at slot
    exact False.elim ((Int.not_lt_of_ge stale) slot)

/-- Across a publication, every previously stored log remains a suffix
    of its new log. Logs put the newest packet first. -/
theorem retained (ok : update mgr s a = some next) (seen : mgr.feed k = some f) :
    ∃ g, next.feed k = some g ∧ List.IsSuffix f.log g.log ∧ f.row.floor ≤ g.row.floor := by
  by_cases same : k = a.key
  · subst k
    obtain ⟨_,g,h,_,_,log,_,_,_,floor⟩ := extended ok seen
    exact ⟨g,h.feed,⟨[(context mgr a,a.packet)],log.symm⟩,floor⟩
  · exact ⟨f,(other ok same).trans seen,⟨[],rfl⟩,Nat.le_refl _⟩

end SoraSwap.OptionsMark

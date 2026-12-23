/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochBoundary
import SoraSwap.CodeEpochCrossing

/-!
The prefix scan has one host per loop pass. At a reached offset, only
queries present in that pass and the returned capacity of a contributing
order need agree. The account below counts passes and capacity calls,
including a call that returns zero. It does not model gas or timing.

The checked first host supplies the reference path. The second host
need not be independently faithful. Symbolic pass logs compare events
and operands, without asserting that arbitrary underlying order bytes
are equal or hidden.
-/
namespace SoraSwap.CodeEpochScanIsolation
open CodeEpochMachine (Cell Event Host)
open CodeEpochScan (Pass Case execute spec agrees increment carried increase)
open CodeEpochPrefix (Answers Faithful Search Reached Located which branch update scan)
open CodeEpochBlocks (Program load)
open CodeC10Policy (Loaded)
open CodeEpochImage (Checked)
open AuctionSettlement (Slot)
open AuctionSettlement.Projection (prior crosses capacity)

structure Visit where
  offset : Nat
  pass : Pass
  charge : Option Nat

structure Report where
  visits : List Visit
  result : Option Nat

def mark (a : Answers) (i : Nat) (p : Pass) : Visit :=
  ⟨i,p,if CodeEpochScan.capacity ∈ p.log then a.amount i else none⟩

def stop (result : Option Nat) : Report := ⟨[],result⟩
def push (v : Visit) (r : Report) : Report := ⟨v :: r.visits,r.result⟩

/-- Instrument the decoded loop, recording completed passes even when
    a later iteration rejects. An unanswered pass contributes no log. -/
def inspect (body : Program) (a : Answers) : Nat → Nat → Nat → Report
  | 0,_,_ => stop none
  | fuel+1,i,sum =>
    match execute body (a.reply i) with
    | none => stop none
    | some p =>
      push (mark a i p) (match p.exit with
        | .abort _ => stop none
        | .found v => stop (if v = carried then some sum else none)
        | .again j v =>
          if j = increment then
            match update (a.amount i) sum v with
            | none => stop none
            | some next => inspect body a fuel (i+1) next
          else stop none)

def report (body : Program) (a : Answers) := inspect body a 65 0 0
def offsets (r : Report) := r.visits.map Visit.offset
def charges (r : Report) :=
  r.visits.filterMap fun v => v.charge.map (fun amount => (v.offset,amount))

variable {x : Loaded} {s : Search} {a b : Answers} {i fuel sum : Nat} {pre : List Slot}

theorem result (body : Program) (a : Answers) (fuel i sum : Nat) :
    (inspect body a fuel i sum).result = CodeEpochPrefix.run body a fuel i sum := by
  induction fuel generalizing i sum with
  | zero => rfl
  | succ fuel ih =>
    rw [inspect,CodeEpochPrefix.run]
    cases execute body (a.reply i) with
    | none => rfl
    | some p =>
      simp only [Option.bind_eq_bind,Option.bind_some,push]
      cases p.exit with
      | abort => rfl
      | found => rfl
      | again j v =>
        by_cases next : j = increment
        · cases value : update (a.amount i) sum v <;> simp [guard,next,value,stop,ih]
        · simp [guard,next,stop]
          rfl

theorem recorded (body : Program) (a : Answers) : (report body a).result = scan body a :=
  result body a 65 0 0

structure Same (s : Search) (a b : Answers) : Prop where
  queries : ∀ i, Reached s i → agrees (a.reply i) (b.reply i) (spec (which s i))
  charged : ∀ i, Reached s i → CodeEpochScan.capacity ∈ (spec (which s i)).log →
    a.amount i = b.amount i

theorem contributes (s : Search) (o : Slot) :
    CodeEpochScan.capacity ∈ (spec (branch s o)).log ↔
      o.status ≠ 2 ∧ o.bid = s.bid ∧ crosses s.market o = true := by
  by_cases cancelled : o.status = 2
  · have quiet : CodeEpochScan.capacity ∉ (spec .cancelled).log := by decide +kernel
    simp [branch,cancelled,quiet]
  · have asked : ∀ matched,
        CodeEpochScan.capacity ∈ (spec (.crosses true matched)).log ↔ matched = true := by
      decide +kernel
    simp only [branch,cancelled,ite_false,asked,Bool.and_eq_true,beq_iff_eq]
    exact ⟨fun h => ⟨cancelled,h⟩,And.right⟩

theorem faithful (first : Faithful s a) (same : Same s a b) : Faithful s b := by
  constructor
  · intro i reached v mem query
    exact (first.reads i reached v mem query).trans (same.queries i reached v mem query)
  · intro i row reached bound read other epoch status side crossesTick
    have call : CodeEpochScan.capacity ∈ (spec (which s i)).log := by
      simp only [which,bound,read,other,epoch,ite_true,ite_false]
      exact (contributes s row.slot).mpr ⟨status,side,crossesTick⟩
    exact (same.charged i reached call).symm.trans
      (first.result i row reached bound read other epoch status side crossesTick)

theorem advance {j v : Cell} (reached : Reached s i)
    (again : (spec (which s i)).exit = .again j v) : Reached s (i+1) := by
  unfold which at again
  split at again
  · rename_i bound
    split at again
    · contradiction
    · rename_i row read
      split at again
      · contradiction
      · rename_i other
        split at again
        · exact .next reached bound read other (by assumption)
        · contradiction
  · contradiction

theorem added (c : Case) {j : Cell} (go : (spec c).exit = .again j increase) :
    CodeEpochScan.capacity ∈ (spec c).log := by
  have diff : carried ≠ increase := by decide
  cases c with
  | crosses present matched =>
    cases matched
    · simp [spec,diff] at go
    · simp [spec]
  | _ => first | contradiction | simp [spec,diff] at go

theorem stable (ok : Checked x) (first : Faithful s a) (same : Same s a b)
    (reached : Reached s i) :
    inspect (load x.file) a fuel i sum = inspect (load x.file) b fuel i sum := by
  induction fuel generalizing i sum with
  | zero => rfl
  | succ fuel ih =>
    have logged : mark a i (spec (which s i)) = mark b i (spec (which s i)) := by
      unfold mark
      split
      · rw [same.charged i reached (by assumption)]
      · rfl
    rw [inspect,inspect,CodeEpochPrefix.step ok first reached,
      CodeEpochPrefix.step ok (faithful first same) reached]
    simp only [logged]
    cases go : (spec (which s i)).exit with
    | found | abort => rfl
    | again j v =>
      have carriedOver : update (a.amount i) sum v = update (b.amount i) sum v := by
        by_cases yes : v = increase
        · subst v
          rw [same.charged i reached (added _ go)]
        · simp [update,yes]
      simp only [carriedOver,ih (advance reached go)]

theorem isolated (ok : Checked x) (first : Faithful s a) (same : Same s a b) :
    report (load x.file) a = report (load x.file) b ∧
    charges (report (load x.file) a) = charges (report (load x.file) b) ∧
    scan (load x.file) a = scan (load x.file) b := by
  have eq : report (load x.file) a = report (load x.file) b := stable ok first same .start
  exact ⟨eq,congrArg charges eq,by rw [← recorded,← recorded,eq]⟩

theorem predecessor {j : Nat} (later : Reached s j) (lt : i < j) :
    ∃ row, i < 64 ∧ s.index (s.first+i) = some row ∧ row.id ≠ s.key ∧ row.epoch = s.epoch := by
  induction later with
  | start => omega
  | @next k row _ bound atIndex other epoch ih =>
    by_cases same : i = k
    · subst k
      exact ⟨row,bound,atIndex,other,epoch⟩
    · exact ih (by omega)

theorem live (ok : Checked x) (first : Faithful s a) (reached : Reached s i) (j : Nat) :
    j ∈ offsets (inspect (load x.file) a fuel i sum) ↔
      Reached s j ∧ i ≤ j ∧ j < i + fuel := by
  induction fuel generalizing i sum with
  | zero =>
    constructor
    · intro h
      cases h
    · rintro ⟨_,_,_⟩
      omega
  | succ fuel ih =>
    rw [inspect,CodeEpochPrefix.step ok first reached]
    by_cases next : Reached s (i+1)
    · obtain ⟨row,bound,read,other,epoch⟩ := predecessor (i := i) next (by omega)
      have here : which s i = branch s row.slot := by simp [which,bound,read,other,epoch]
      obtain ⟨v,again,value⟩ := CodeEpochPrefix.carry (sum := sum) first reached bound read other epoch
      rw [here]
      simp only [again,ite_true,value]
      change j ∈ i :: offsets (inspect _ a fuel (i+1) (sum + CodeEpochPrefix.share s row.slot)) ↔ _
      rw [List.mem_cons,ih next]
      by_cases eq : j = i
      · subst j
        simp [reached]
      · refine ⟨?_,fun h => Or.inr ⟨h.1,by omega,by omega⟩⟩
        rintro (same | ⟨r,le,lt⟩)
        · contradiction
        · exact ⟨r,by omega,by omega⟩
    · have last (later : Reached s j) : j ≤ i := by
        apply Nat.le_of_not_gt
        intro beyond
        obtain ⟨row,bound,read,other,epoch⟩ := predecessor (i := i) later (by omega)
        exact next (.next reached bound read other epoch)
      have final : j ∈ [i] ↔ Reached s j ∧ i ≤ j ∧ j < i + (fuel+1) := by
        rw [List.mem_singleton]
        exact ⟨fun eq => ⟨eq.symm ▸ reached,by omega,by omega⟩,
          fun h => Nat.le_antisymm (last h.1) h.2.1⟩
      simp only
      cases go : (spec (which s i)).exit with
      | found | abort => exact final
      | again => exact False.elim (next (advance reached go))

/-- Also on rejection the agreement domain is exactly the observed
    offsets, including an exhaustion check at 64 when one is reached. -/
theorem observed (ok : Checked x) (first : Faithful s a) :
    i ∈ offsets (report (load x.file) a) ↔ Reached s i := by
  rw [report,live ok first .start]
  refine ⟨And.left,fun r => ⟨r,Nat.zero_le _,?_⟩⟩
  cases r <;> omega

theorem visited (hit : Located s i pre) (reached : Reached s i) (j : Nat) (inside : j ≤ pre.length) :
    Reached s (i+j) := by
  induction hit generalizing j with
  | here =>
    have z : j = 0 := by simp at inside; exact inside
    exact z.symm ▸ reached
  | @earlier i row rest bound read other epoch _ ih =>
    cases j with
    | zero => exact reached
    | succ j =>
      rw [show i + (j+1) = i+1+j by omega]
      exact ih (.next reached bound read other epoch) j (by simpa using inside)

/-- The matching row is visited. Neither its successor nor any later
    offset is part of the agreement hypothesis. -/
theorem reached_iff (hit : Located s 0 pre) : Reached s i ↔ i ≤ pre.length := by
  constructor
  · intro seen
    obtain ⟨_,target,atTarget,name⟩ := CodeEpochPrefix.index hit
    rw [Nat.zero_add] at atTarget
    induction seen with
    | start => exact Nat.zero_le _
    | @next j row _ _ read other _ ih =>
      have diff : j ≠ pre.length := by
        intro eq
        rw [eq,atTarget] at read
        exact other ((Option.some.inj read).symm ▸ name)
      omega
  · intro le
    simpa using visited hit .start i le

def found (r : Report) :=
  r.visits.filterMap fun v => match v.pass.exit with
    | .found _ => some v.offset
    | _ => none

def requests (s : Search) : Nat → List Slot → List (Nat × Nat)
  | _,[] => []
  | i,o :: tail =>
    let rest := requests s (i+1) tail
    if o.status ≠ 2 ∧ o.bid = s.bid ∧ crosses s.market o = true then
      (i,capacity s.market o) :: rest
    else rest

theorem requested (first : Faithful s a) (reached : Reached s i) {row : CodeEpochPrefix.Item}
    (bound : i < 64) (read : s.index (s.first+i) = some row)
    (other : row.id ≠ s.key) (epoch : row.epoch = s.epoch)
    {r : Report} {tail : List Slot} (rest : charges r = requests s (i+1) tail) :
    charges (push (mark a i (spec (branch s row.slot))) r) = requests s i (row.slot :: tail) := by
  unfold charges at rest ⊢
  simp only [push,List.filterMap_cons,mark,contributes,requests,rest]
  by_cases yes : row.slot.status ≠ 2 ∧ row.slot.bid = s.bid ∧ crosses s.market row.slot = true
  · simp only [ite_eq_left yes,first.result i row reached bound read other epoch yes.1 yes.2.1 yes.2.2]
    rfl
  · simp only [ite_eq_right yes]
    rfl

theorem path (ok : Checked x) (first : Faithful s a) (hit : Located s i pre)
    (reached : Reached s i) (enough : pre.length < fuel) :
    let r := inspect (load x.file) a fuel i sum
    offsets r = List.range' i (pre.length+1) ∧ found r = [i+pre.length] ∧
      charges r = requests s i pre := by
  induction hit generalizing fuel sum with
  | @here i row bound read name =>
    cases fuel with
    | zero => omega
    | succ f =>
      have endPass : which s i = .found := by simp [which,bound,read,name]
      rw [inspect,CodeEpochPrefix.step ok first reached,endPass]
      exact ⟨rfl,rfl,rfl⟩
  | @earlier i row tail bound read other epoch _ ih =>
    rw [List.length_cons] at enough
    cases fuel with
    | zero => omega
    | succ f =>
      have here : which s i = branch s row.slot := by simp [which,bound,read,other,epoch]
      obtain ⟨v,again,value⟩ := CodeEpochPrefix.carry (sum := sum) first reached bound read other epoch
      obtain ⟨order,hit,calls⟩ := ih (fuel := f) (sum := sum + CodeEpochPrefix.share s row.slot)
        (.next reached bound read other epoch) (by omega)
      rw [inspect,CodeEpochPrefix.step ok first reached,here]
      simp only [again,ite_true,value]
      refine ⟨?_,?_,requested first reached bound read other epoch calls⟩
      · rw [List.range'_succ,List.length_cons]
        exact congrArg (i :: ·) order
      · unfold found at hit ⊢
        simp only [push,List.filterMap_cons,mark,again,hit,List.length_cons]
        rw [show i + (tail.length+1) = i+1+tail.length by omega]

theorem firstHit (ok : Checked x) (first : Faithful s a) (hit : Located s 0 pre) :
    let r := report (load x.file) a
    offsets r = List.range (pre.length+1) ∧ found r = [pre.length] ∧
      charges r = requests s 0 pre ∧ r.result = some (prior s.market s.bid pre) := by
  have bound := (CodeEpochPrefix.index hit).1
  obtain ⟨order,index,calls⟩ := path (fuel := 65) (sum := 0) ok first hit .start (by omega)
  refine ⟨by rw [List.range_eq_range']; exact order,by simpa [report] using index,calls,?_⟩
  rw [recorded]
  exact (CodeEpochPrefix.exact ok first).mpr ⟨_,hit,rfl⟩

/-- In this block the Name key is the row fetched from the index,
    unlike the outer frame whose local Name key is the target ID. -/
def rowKey : Event → Bool
  | .lookup (.key _ (.encoded 7 arg)) => arg == CodeEpochScan.prior
  | _ => true

theorem localRows (c : Case) : (spec c).log.all rowKey = true := by
  cases c with
  | crosses status matched => cases status <;> cases matched <;> decide +kernel
  | _ => decide +kernel

theorem unrelated (c : Case) (h k : Host) {other : Cell} (diff : other ≠ CodeEpochScan.prior) :
    agrees h (CodeEpochBoundary.replace other h k) (spec c) := by
  intro v mem _
  have key := List.all_eq_true.mp (localRows c) v mem
  unfold CodeEpochBoundary.replace
  split
  · split
    · rename_i chosen
      simp only [Bool.and_eq_true,beq_iff_eq] at chosen
      simp only [rowKey,beq_iff_eq] at key
      exact False.elim (diff (chosen.2.symm.trans key))
    · rfl
  · rfl

open CodeEpochCrossing (Reads answers submit)
open CodeEpochIndex (request earlier)

def principal (s : Search) (i : Nat) :=
  (s.index (s.first+i)).map fun r => (r.slot.bid,r.slot.amount)

theorem valued (ok : Checked x) (positive : 0 < s.market.tick) (h : Nat → Host) (i : Nat) :
    (answers x s h).amount i =
      (principal s i).map fun p => capacity s.market ⟨p.1,p.2,0,0⟩ := by
  simp only [answers,principal,Option.bind_eq_bind,CodeEpochNumeric.capacity_ticks ok _ positive]
  cases s.index (s.first+i) <;> rfl

variable {t : Search} {h k : Nat → Host}

/-- With the same market, the second amount source needs the same side
    and deposit only on passes that requested capacity. Its remaining
    rows and the answers to unqueried tests are unrestricted. The first
    host supplies the checked comparisons, including ID equality. -/
theorem alternate (ok : Checked x) (positive : 0 < s.market.tick) (reads : Reads s h)
    (market : t.market = s.market)
    (events : ∀ i, Reached s i → agrees (h i) (k i) (spec (which s i)))
    (used : ∀ i, Reached s i → CodeEpochScan.capacity ∈ (spec (which s i)).log →
      principal s i = principal t i) :
    report (load x.file) (answers x s h) = report (load x.file) (answers x t k) ∧
    scan (load x.file) (answers x s h) = scan (load x.file) (answers x t k) := by
  have same : Same s (answers x s h) (answers x t k) := by
    refine ⟨events,?_⟩
    intro i reached call
    rw [valued ok positive,valued ok (s := t) (market.symm ▸ positive),market,used i reached call]
  obtain ⟨sameLog,_,sameResult⟩ := isolated ok (CodeEpochCrossing.faithful ok positive reads) same
  exact ⟨sameLog,sameResult⟩

theorem replace (ok : Checked x) (positive : 0 < s.market.tick) (reads : Reads s h)
    (other : Nat → Cell) (diff : ∀ i, Reached s i → other i ≠ CodeEpochScan.prior)
    (new : Nat → Host) :
    let changed := fun i => CodeEpochBoundary.replace (other i) (h i) (new i)
    report (load x.file) (answers x s h) = report (load x.file) (answers x s changed) ∧
    scan (load x.file) (answers x s h) = scan (load x.file) (answers x s changed) := by
  exact alternate ok positive reads rfl
    (fun i reached => unrelated _ _ _ (diff i reached)) (fun _ _ _ => rfl)

variable {n : Nat} {archive : AuctionArchives.Archive n} {manager : AuctionPosted.Manager n}
  {id j : Nat} {o : AuctionBook.Projection.Row n} {paid : List Nat}

/-- At a live order in a closed archive it suffices to preserve only
    queries up to and including its first occurrence. With unchanged
    settlement inputs this also preserves the entire payout proposal. -/
theorem archived (ok : Checked x) (closed : AuctionArchives.Closed manager.pool archive)
    (lookup : archive.book.lookup id = some (o,j)) (live : o.slot.status = 1)
    (positive : 0 < archive.epoch.tick)
    (reads : Reads (request archive paid id o.slot.bid) h)
    (events : ∀ i, i ≤ j → agrees (h i) (k i) (spec (which (request archive paid id o.slot.bid) i)))
    (user : Fin n) :
    let book := request archive paid id o.slot.bid
    let r := report (load x.file) (answers x book k)
    report (load x.file) (answers x book h) = r ∧
    offsets r = List.range (j+1) ∧ found r = [j] ∧ charges r = requests book 0 (earlier archive paid j) ∧
    scan (load x.file) (answers x book k) = some (prior archive.epoch o.slot.bid (earlier archive paid j)) ∧
    submit x manager user archive paid id o.slot h = submit x manager user archive paid id o.slot k := by
  let book := request archive paid id o.slot.bid
  have hit := CodeEpochIndex.first (paid := paid) closed lookup live
  have count : (earlier archive paid j).length = j := by
    obtain ⟨_,_,_,_,_,_,history,_⟩ := closed
    obtain ⟨_,_,left,right,split,len,_⟩ := AuctionBook.locate history lookup live
    unfold earlier
    rw [split,← len,List.take_left,List.length_map]
  have same : Same book (answers x book h) (answers x book k) := by
    refine ⟨fun i reached => events i ?_,fun _ _ _ => rfl⟩
    rw [← count]
    exact (reached_iff hit).mp reached
  have first := CodeEpochCrossing.faithful ok (book := book) positive reads
  have second := faithful first same
  obtain ⟨logged,_,scanned⟩ := isolated ok first same
  obtain ⟨order,matchAt,charged,_⟩ := firstHit ok second hit
  rw [count] at order matchAt
  refine ⟨logged,order,matchAt,charged,CodeEpochIndex.measured ok closed lookup live second,?_⟩
  funext main readHost firstMove secondMove
  unfold submit CodeEpochSettled.propose
  unfold book at scanned
  rw [scanned]

end SoraSwap.CodeEpochScanIsolation

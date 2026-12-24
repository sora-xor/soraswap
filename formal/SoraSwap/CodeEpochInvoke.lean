/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochSearch
import SoraSwap.CodeEpochRecord

/-! The decoded `close_epoch` and its trigger, executed on storage, do what
`AuctionResume.Projection.invoke` says: the same error, or the same place in
the price search, or the same closed epoch. -/
namespace SoraSwap.CodeEpochInvoke
open CodeEpochMachine CodeEpochExec CodeEpochHelpers CodeEpochTotals
open CodeEpochSearch CodeEpochRecord CodeEpochFinal
open CodeEpochBlocks (known)
open CodeEpochNumeric (Value Scale digits)
open CodeEpochReplay (query)
open AuctionScan (Table)
open AuctionSettlement (Epoch)
open AuctionSettlement.Projection (unit)
open AuctionClose.Projection (Grid Action blank)
open AuctionTotals.Projection (Totals Record imbalance)
open AuctionErrors.Projection (Cause nominal)
open AuctionResume.Projection (Progress pass totals)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {now d key stop active status deadline : Nat} {m : Memory} {t : Table}
  {codes : Nat → Nat} {g : Grid} {p : Progress} {base_ quote_ : Bool}

/-- A configured auction in storage. The two flags say whether the asset
definitions exist. -/
structure Auction (m : Memory) (t : Table) (codes : Nat → Nat) (g : Grid) (p : Progress)
    (key stop active status deadline : Nat) (base_ quote_ : Bool) : Prop where
  rows : Rows m t codes key stop g.baseScale g.quoteScale
  place : Placed m g p
  status : m.read (.scalar 0) = some (.integer status)
  deadline : m.read (.scalar 19) = some (.integer deadline)
  active : m.read (.scalar 25) = some (.integer active)
  base : ∃ i, m.read (.scalar 33) = some (.asset i) ∧
    m.coin i = if base_ then some g.baseScale else none
  quote : ∃ i, m.read (.scalar 29) = some (.asset i) ∧
    m.coin i = if quote_ then some g.quoteScale else none

/-- What `configure_epoch` and every earlier call have established. -/
structure Sound (t : Table) (g : Grid) (p : Progress) (stop : Nat) : Prop where
  tick : 0 < p.tick
  spacing : 0 < g.spacing
  best : p.best.first ≤ p.best.last
  seen : p.best.last ≤ p.tick
  rows : ∀ i, t.first = some i → i ≤ stop

/-- The six fields and the archive of a closed epoch. -/
def finished (m : Memory) (g : Grid) (key : Nat) (e : Epoch) (at_ : Nat) : Memory :=
  archived (closed m e.status e.tick at_ (base g e.matched) (base g e.bids) (base g e.asks)) key
    (.integer e.status) (.integer e.tick) (base g e.matched) (base g e.bids) (base g e.asks)

/-- The storage after a call with this outcome. Nothing else changes. -/
def commit (m : Memory) (g : Grid) (key : Nat) (o : AuctionResume.Projection.Outcome) : Memory :=
  let searched := match o.progress with
    | some q => save m g q
    | none => m
  let ended := match o.action.write with
    | some (e,at_) => finished searched g key e at_
    | none => searched
  if o.action.disable then {ended with armed := false} else ended

/-- The close itself leaves the trigger to its caller. -/
def quietly (o : AuctionResume.Projection.Outcome) :
    AuctionResume.Projection.Outcome := {o with action := {o.action with disable := false}}

def answer (m : Memory) (g : Grid) (key : Nat) : Except Cause AuctionResume.Projection.Outcome → CodeEpochExec.Outcome
  | .error c => .error (code c)
  | .ok o => .ok ([.raw 0],commit m g key o)

theorem decided {α : Type} [DecidableEq α] (a b : α) : (a == b) = decide (a = b) := rfl

/-- Evaluate a call of the close outside its loop. -/
macro "path" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| evaluate [guard,pathLog,pathHost,pathStop,before,quiet,orders,searching,CodeEpochFinal.steps,middle,
    spread,CodeEpochFinal.matched,sameVolume,sameGap,CodeEpochFinal.reads,CodeEpochLoops.scalar,
    CodeEpochLoops.firstKey,base,CodeEpochNumeric.compare,literal2,literal6,
    literal21,literal34,bne,decided,$xs,*])

theorem recorded (here : m.read (.scalar 46) = some (.integer key)) (e : Epoch) (two : e.status = 2)
    (at_ : Nat) :
    exec known now (d+2) .record [.integer e.tick,base g e.matched,base g e.bids,base g e.asks,
        .integer at_] m = some (.ok ([.raw 0],finished m g key e at_)) := by
  rw [finished,two]
  exact record here

theorem gapped (v : Totals) :
    exec known now (d+1) .distance [base g v.bid,base g v.ask] m =
      some (.ok ([base g (imbalance v)],m)) := by
  have := distance (now := now) (d := d) (m := m) (v.bid * unit g.baseScale) (v.ask * unit g.baseScale)
  rw [scaled] at this
  exact this

/-- The last call: the midpoint of the best prices, or the first of them. -/
theorem settled (book : Auction m t codes g p key stop active 1 deadline true true)
    (sound : Sound t g p stop) (native : Bool) (due : ¬now < deadline) (some_ : active ≠ 0)
    (past : ¬p.tick ≤ g.upper) :
    exec known now (d+4) .closing [.integer (if native then 0 else 1)] m =
      some (match AuctionResume.Projection.settle (fun tick => totals t (sides codes) key stop (blank g tick)) g p.best with
        | .error c => .error (code c)
        | .ok e => .ok ([.raw 0],finished m g key e now)) := by
  have on := CodeEpochHelpers.active (now := now) (d := d+2) (m := m) book.status
  rw [ite_eq_left rfl] at on
  obtain ⟨rows,⟨upper,spacing,tick,first,last,matched_,gap_,bids,asks⟩,status_,deadline_,active_,
    ⟨i,coin_,base_⟩,⟨j,quoted,quote_⟩⟩ := book
  have here := rows.epoch
  have wide := sound.spacing
  have order := sound.best
  simp only [ite_true] at base_ quote_
  have s1 := scale (now := now) (d := d+2) base_
  have s2 := scale (now := now) (d := d+2) quote_
  have b := CodeEpochNumeric.positive g.baseScale
  have eq (x y : Nat) : (x * unit g.baseScale = y * unit g.baseScale) = (x = y) :=
    propext (Nat.mul_right_cancel_iff b)
  -- The midpoint, with its arithmetic in the order of the contract.
  obtain ⟨n,steps_⟩ : ∃ n, (p.best.last - p.best.first) / g.spacing / 2 = n := ⟨_,rfl⟩
  obtain ⟨mid,mid_⟩ : ∃ mid, p.best.first + n * g.spacing = mid := ⟨_,rfl⟩
  have a1 : CodeEpochNumeric.binary 0x10106 (.integer p.best.last) (.integer p.best.first) =
      .integer (p.best.last - p.best.first) := by simp [CodeEpochNumeric.binary,order]
  have a2 : CodeEpochNumeric.binary 0x10108 (.integer (p.best.last - p.best.first))
      (.integer g.spacing) = .integer ((p.best.last - p.best.first) / g.spacing) := by
    simp [CodeEpochNumeric.binary,Nat.ne_of_gt wide]
  have a3 : CodeEpochNumeric.binary 0x10108 (.integer ((p.best.last - p.best.first) / g.spacing))
      (.integer 2) = .integer n := by rw [← steps_]; simp [CodeEpochNumeric.binary]
  have a4 : CodeEpochNumeric.binary 0x10107 (.integer n) (.integer g.spacing) =
      .integer (n * g.spacing) := rfl
  have a5 : CodeEpochNumeric.binary 0x10105 (.integer p.best.first) (.integer (n * g.spacing)) =
      .integer mid := by rw [← mid_]; rfl
  have keep : exec known now (d+3) .record [.integer p.best.first,base g p.best.matched,
      base g p.best.bids,base g p.best.asks,.integer now] m = some (.ok ([.raw 0],finished m g key
        (AuctionClose.Cache.store g p.best.first p.best.matched (p.best.bids,p.best.asks)) now)) :=
    recorded (d := d+1) here (AuctionClose.Cache.store g p.best.first p.best.matched
      (p.best.bids,p.best.asks)) rfl now
  simp only [AuctionResume.Projection.settle,steps_,mid_]
  simp only [base] at matched_ gap_ bids asks keep
  by_cases flat : n > 0
  case neg =>
    obtain rfl : n = 0 := by omega
    rw [ite_eq_right (by simp : ¬((0 : Nat) > 0 ∧ p.best.matched > 0))]
    refine complete (pathTrace .flat) (by rfl) ?_
    path []
  by_cases empty : p.best.matched > 0
  case neg =>
    have zero : p.best.matched = 0 := by omega
    rw [ite_eq_right (by simp [zero] : ¬(n > 0 ∧ p.best.matched > 0))]
    rw [zero,Nat.zero_mul] at matched_ keep
    refine complete (pathTrace .empty) (by rfl) ?_
    path [zero]
  have filled := Nat.mul_pos empty b
  rw [ite_eq_left (⟨flat,empty⟩ : n > 0 ∧ p.best.matched > 0)]
  have read := totals_eq (now := now) (d := d) (e := blank g mid) rows
    (show 0 < mid by have := Nat.mul_pos flat wide; omega)
  cases found : totals t (sides codes) key stop (blank g mid) with
  | error c =>
    rw [found] at read
    have read : exec known now (d+3) .totals [.integer mid,.integer (digits g.baseScale),
      .integer (digits g.quoteScale)] m = some (.error (code c)) := read
    refine complete (pathTrace .midpoint) (by rfl) ?_
    path [Except.bind]
  | ok v =>
    rw [found] at read
    have read : exec known now (d+3) .totals [.integer mid,.integer (digits g.baseScale),
      .integer (digits g.quoteScale)] m =
        some (.ok ([base g v.bid,base g v.ask,base g v.volume],m)) := read
    have apart := gapped (now := now) (d := d+2) (m := m) (g := g) v
    have move : exec known now (d+3) .record [.integer mid,base g p.best.matched,
        base g v.bid,base g v.ask,.integer now] m = some (.ok ([.raw 0],finished m g key
          (AuctionClose.Cache.store g mid p.best.matched (v.bid,v.ask)) now)) :=
      recorded (d := d+1) here (AuctionClose.Cache.store g mid p.best.matched (v.bid,v.ask)) rfl now
    simp only [base] at read apart move
    by_cases same : v.volume = p.best.matched
    case neg =>
      refine complete (pathTrace .other) (by rfl) ?_
      path [eq,Except.bind]
    by_cases level : imbalance v = p.best.gap
    case neg =>
      refine complete (pathTrace .uneven) (by rfl) ?_
      path [eq,Except.bind]
    · refine complete (pathTrace .midpoint) (by rfl) ?_
      path [eq,Except.bind]

/-- The whole closing frame. Its argument is one for `close_epoch` and zero
for the trigger, which has already checked that the epoch is active. -/
theorem closing (book : Auction m t codes g p key stop active status deadline base_ quote_)
    (sound : Sound t g p stop) (native : Bool) (alive : native = true → status = 1) :
    exec known now (d+4) .closing [.integer (if native then 0 else 1)] m =
      some (answer m g key ((AuctionResume.Projection.invoke t (sides codes) key stop active g p native status deadline now
        base_ quote_).map quietly)) := by
  have on := CodeEpochHelpers.active (now := now) (d := d+2) book.status
  have whole := book
  obtain ⟨rows,⟨upper,spacing,tick,first,last,matched_,gap_,bids,asks⟩,status_,deadline_,active_,
    ⟨i,coin_,defined_⟩,⟨j,quoted,priced_⟩⟩ := book
  have here := rows.epoch
  by_cases inactive : status ≠ 1
  · obtain rfl : native = false := by
      cases native with
      | false => rfl
      | true => exact absurd (alive rfl) inactive
    rw [ite_eq_right inactive] at on
    refine complete (pathTrace .flat) rfl ?_
    path [answer,AuctionResume.Projection.invoke,Except.map,code,AuctionErrors.Projection.code,nominal]
  obtain rfl : status = 1 := Decidable.not_not.mp inactive
  rw [ite_eq_left rfl] at on
  by_cases early : now < deadline
  · cases native
    · refine complete (pathTrace (.early false)) rfl ?_
      path [answer,AuctionResume.Projection.invoke,Except.map,code,AuctionErrors.Projection.code,nominal]
    · refine complete (pathTrace (.early true)) rfl ?_
      path [answer,AuctionResume.Projection.invoke,Except.map,commit,quietly]
  by_cases none_ : active = 0
  · subst active
    have kept := recorded (now := now) (d := d+1) (g := g) here (blank g 0) rfl now
    have kept : exec known now (d+3) .record [.integer 0,.qty 0,.qty 0,.qty 0,.integer now] m =
      some (.ok ([.raw 0],finished m g key (blank g 0) now)) := by
        simpa [blank,base] using kept
    refine complete (pathTrace .idle) (by rfl) ?_
    path [answer,AuctionResume.Projection.invoke,Except.map,commit,quietly]
  cases base_ with
  | false =>
    have gone := noScale (now := now) (d := d+2) (by simpa using defined_)
    refine complete (pathTrace .flat) (by rfl) ?_
    path [answer,AuctionResume.Projection.invoke,Except.map,code,AuctionErrors.Projection.code,nominal]
  | true =>
  have s1 := scale (now := now) (d := d+2) (by simpa using defined_)
  cases quote_ with
  | false =>
    have gone := noScale (now := now) (d := d+2) (by simpa using priced_)
    refine complete (pathTrace .flat) (by rfl) ?_
    path [answer,AuctionResume.Projection.invoke,Except.map,code,AuctionErrors.Projection.code,nominal]
  | true =>
  have s2 := scale (now := now) (d := d+2) (by simpa using priced_)
  by_cases past : ¬p.tick ≤ g.upper
  · rw [settled whole sound native early none_ past]
    simp only [AuctionResume.Projection.invoke,early,none_,past,ne_eq,not_true_eq_false,ite_false,Bool.true_eq_false]
    cases AuctionResume.Projection.settle (fun tick => totals t (sides codes) key stop (blank g tick))
      g p.best <;> rfl
  have more : p.tick ≤ g.upper := Decidable.not_not.mp past
  have start := rows.first
  have count := rows.stop
  cases found : t.first with
  | none =>
    rw [found] at start
    refine complete (pathTrace (.sweep false)) (by rfl) ?_
    path [answer,AuctionResume.Projection.invoke,Except.map,code,AuctionErrors.Projection.code,nominal]
  | some f =>
    rw [found] at start
    have ordered := sound.rows f found
    have size : CodeEpochNumeric.binary 0x10106 (.integer stop) (.integer f) =
        .integer (stop - f) := by simp [CodeEpochNumeric.binary,ordered]
    rw [entered (by rfl),again (vs := words now g (stop - f) 0 p) (k := m)
      (pathTrace (.sweep true)) rfl rfl (by path [words])]
    refine (searched rows upper spacing 62 (stop - f) 2 0 p rfl sound.tick).trans ?_
    simp only [AuctionResume.Projection.invoke,early,none_,more,found,ne_eq,not_true_eq_false,ite_false,ite_true,
      Bool.true_eq_false]
    cases pass (fun tick => totals t (sides codes) key stop (blank g tick)) g (stop - f) 2 0 p <;> rfl

/-! ## The two entrypoints -/

/-- Without the trigger no outcome disables it. With it, exactly the calls
which close the epoch do. Every written epoch is closed. -/
theorem outcomes {t : Table} {side : AuctionErrors.Projection.Side} {native : Bool}
    {o : AuctionResume.Projection.Outcome} (alive : native = true → status = 1)
    (ran : AuctionResume.Projection.invoke t side key stop active g p native status deadline now
      base_ quote_ = .ok o) :
    o.action.disable = (native && o.action.write.isSome) ∧
      (∀ e at_, o.action.write = some (e,at_) → e.status = 2) ∧
      (o.action.write.isSome → o.progress = none) := by
  unfold AuctionResume.Projection.invoke at ran
  dsimp only at ran
  split at ran
  · cases native with
    | false => simp at ran
    | true => exact absurd (alive rfl) ‹_›
  split at ran
  · cases native <;> simp at ran
    subst o; simp
  split at ran
  · simp only [Except.ok.injEq] at ran
    subst o
    exact ⟨by simp,by rintro e a h; cases h; rfl,by simp⟩
  split at ran
  · contradiction
  split at ran
  · contradiction
  split at ran
  · split at ran
    · contradiction
    · generalize pass _ g _ 2 0 p = r at ran
      cases r with
      | error c => simp [Except.bind] at ran
      | ok q =>
        simp only [Except.bind,Except.ok.injEq] at ran
        subst o; simp
  · cases h : AuctionResume.Projection.settle (fun tick => totals t side key stop (blank g tick))
        g p.best with
    | error c => simp [h,Except.bind] at ran
    | ok e =>
      simp only [h,Except.bind,Except.ok.injEq] at ran
      subst o
      refine ⟨by simp,?_,by simp⟩
      rintro e' a eq
      cases eq
      unfold AuctionResume.Projection.settle at h
      dsimp only at h
      split at h
      · cases r : totals t side key stop (blank g (p.best.first +
            (p.best.last - p.best.first) / g.spacing / 2 * g.spacing)) with
        | error c => simp [r,Except.bind] at h
        | ok v =>
          simp only [r,Except.bind] at h
          split at h <;> cases h <;> rfl
      · cases h; rfl

theorem close (book : Auction m t codes g p key stop active status deadline base_ quote_)
    (sound : Sound t g p stop) :
    exec known now (d+5) (.root .close) [] m =
      some (answer m g key (AuctionResume.Projection.invoke t (sides codes) key stop active g p false
        status deadline now base_ quote_)) := by
  have inner : exec known now (d+4) .closing [.integer 1] m = _ :=
    closing book sound false (by simp)
  have same : (AuctionResume.Projection.invoke t (sides codes) key stop active g p false status
      deadline now base_ quote_).map quietly = AuctionResume.Projection.invoke t (sides codes) key
        stop active g p false status deadline now base_ quote_ := by
    cases ran : AuctionResume.Projection.invoke t (sides codes) key stop active g p false status
        deadline now base_ quote_ with
    | error c => rfl
    | ok o =>
      have quiet := (outcomes (by simp) ran).1
      simp only [Except.map,quietly]
      rw [← show o.action.disable = false by simpa using quiet]
  rw [same] at inner
  refine complete closeTrace rfl ?_
  cases h : AuctionResume.Projection.invoke t (sides codes) key stop active g p false status
      deadline now base_ quote_ with
  | error c => rw [h] at inner; simp only [answer] at inner ⊢; path []
  | ok o => rw [h] at inner; simp only [answer] at inner ⊢; path []

/-- The status after a close which started from an active epoch. -/
theorem after (open_ : m.read (.scalar 0) = some (.integer 1)) {o : AuctionResume.Projection.Outcome}
    (two : ∀ e at_, o.action.write = some (e,at_) → e.status = 2) :
    (commit m g key (quietly o)).read (.scalar 0) =
      some (.integer (if o.action.write.isSome then 2 else 1)) := by
  obtain ⟨progress,write,disable⟩ := o
  cases write with
  | none => cases progress <;> simp [commit,quietly,save,Memory.write,open_]
  | some w =>
    have := two w.1 w.2 rfl
    by_cases k : 0 < key <;> simp [commit,quietly,finished,archived,closed,Memory.write,k,this]

theorem trigger (book : Auction m t codes g p key stop active status deadline base_ quote_)
    (sound : Sound t g p stop) :
    exec known now (d+5) (.root .trigger) [] m =
      some (answer m g key (AuctionResume.Projection.invoke t (sides codes) key stop active g p true
        status deadline now base_ quote_)) := by
  have named := triggerName (now := now) (d := d+3) (m := m)
  have here := book.status
  by_cases inactive : status ≠ 1
  · refine complete (triggerTrace true false) rfl ?_
    path [literal56,triggerLog,triggerHost,CodeEpochFinal.status,disabled,answer,
      AuctionResume.Projection.invoke,commit]
  obtain rfl : status = 1 := Decidable.not_not.mp inactive
  have inner : exec known now (d+4) .closing [.integer 0] m = _ :=
    closing book sound true (by simp)
  cases h : AuctionResume.Projection.invoke t (sides codes) key stop active g p true 1
      deadline now base_ quote_ with
  | error c =>
    rw [h] at inner
    simp only [answer,Except.map] at inner ⊢
    refine complete (triggerTrace false false) rfl ?_
    path [literal56,triggerLog,triggerHost,CodeEpochFinal.status,disabled]
  | ok o =>
    rw [h] at inner
    obtain ⟨off,two,_⟩ := outcomes (by simp) h
    have next := after (g := g) (key := key) here two
    simp only [Bool.true_and] at off
    have result : commit m g key o = if o.action.write.isSome then
        {commit m g key (quietly o) with armed := false} else commit m g key (quietly o) := by
      rw [← off]
      cases off_ : o.action.disable <;> simp [commit,quietly,off_]
    rw [answer,result]
    simp only [answer,Except.map] at inner
    generalize commit m g key (quietly o) = k at inner next ⊢
    have named := triggerName (now := now) (d := d+3) (m := k)
    refine complete (triggerTrace false o.action.write.isSome) rfl ?_
    cases w : o.action.write.isSome <;> simp only [w,ite_true,Bool.false_eq_true,ite_false] at next ⊢ <;>
      path [literal56,triggerLog,triggerHost,CodeEpochFinal.status,disabled]

end SoraSwap.CodeEpochInvoke

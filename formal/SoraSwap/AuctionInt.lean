/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionGrid

/-!
Integer range obligations for the auction. The outer Option marks a failed
integer check. The existing Except inside it keeps nominal contract faults.
The counters and prices are nonnegative. The finish tree uses signed tdiv.
-/
namespace SoraSwap.AuctionInt

open AuctionBook.Projection (Config Book Row nextIndex slots)
open AuctionClose (Pool)
open AuctionClose.Projection (Grid legal blank compute)
open AuctionScan (Table Indexed)
open AuctionTotals.Projection (Totals Pair Record update imbalance)
open AuctionErrors.Projection (Cause Side visit rows totals sweep finish clearing)
open AuctionFinish (Price steps midpoint)
open AuctionSettlement (Epoch)

def limit : Nat := 2^511 - 1

theorem literal : 64 ≤ limit := by decide +kernel

def narrow (x : Int) : Option Int :=
  if -(2^511 : Int) ≤ x ∧ x ≤ (limit : Int) then some x else none

theorem fits {x : Nat} (h : x ≤ limit) : narrow (x : Int) = some (x : Int) := by
  have bottom : -(2^511 : Int) ≤ 0 := by decide +kernel
  unfold narrow
  rw [ite_eq_left (by omega)]

-- The same check on the nonnegative representation of counters and indexes.
def nat (x : Nat) := if x ≤ limit then some x else none

theorem nat_ok {x : Nat} (h : x ≤ limit) : nat x = some x := ite_eq_left h

theorem cast (x : Nat) : (nat x).map Int.ofNat = narrow x := by
  by_cases h : x ≤ limit
  · rw [nat_ok h, fits h]; rfl
  · unfold narrow nat
    rw [ite_eq_right h,ite_eq_right (by omega)]
    rfl

variable {n : Nat} {p : Pool n} {c : Config} {b : Book n} {t : Table}
  {before locked : Ledger.State n} {g : Grid} {w : Record} {i first stop fuel : Nat}

/-- The addition precedes the stop test. At the cap there is no addition. -/
def checkedRows (t : Table) (side : Side) (key stop : Nat) (e : Epoch) (first : Nat) :
    Nat → Nat → Pair → Option (Except Cause Pair)
  | 0, _, a => some (.ok a)
  | k+1, offset, a => do
    let j ← nat (first + offset)
    if j ≥ stop then return .ok a
    match visit t side key e j a with
    | .error f => return .error f
    | .ok v => checkedRows t side key stop e first k (← nat (offset+1)) v

theorem row_bounds (next : stop ≤ limit) (here : first+i ≤ stop)
    (room : i < 64) :
    first ≤ limit ∧ i ≤ limit ∧ first+i ≤ limit ∧ i+1 ≤ limit ∧
      (first+i < stop → first+(i+1) ≤ stop) := by
  have := literal
  omega

theorem rows_exact (t : Table) (side : Side) (key : Nat) (e : Epoch) (a : Pair)
    (next : stop ≤ limit) (here : first+i ≤ stop) (budget : i+fuel = 64) :
    checkedRows t side key stop e first fuel i a =
      some (rows t side key stop e fuel (first+i) a) := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_,_,index,inc,advance⟩ := row_bounds next here (by omega)
    rw [checkedRows, rows, nat_ok index]
    simp only [bind, Option.bind]
    split
    · rfl
    · rename_i more
      cases visit t side key e (first+i) a with
      | error => rfl
      | ok v =>
        rw [nat_ok inc]
        exact ih _ (advance (Nat.lt_of_not_ge more)) (by omega)

def checkedTotals (t : Table) (side : Side) (key stop : Nat) (e : Epoch) :
    Option (Except Cause Totals) :=
  match t.first with
  | none => some (.error .first)
  | some first => (checkedRows t side key stop e first 64 0 (0,0)).map AuctionLoop.packet

theorem totals_exact (t : Table) (side : Side) (key : Nat) (e : Epoch)
    (next : stop ≤ limit) (starts : ∀ j, t.first = some j → j ≤ stop) :
    checkedTotals t side key stop e = some (totals t side key stop e) := by
  unfold checkedTotals totals
  cases h : t.first with
  | none => rfl
  | some j =>
    simp only [rows_exact t side key e (0,0) next (first := j) (i := 0) (starts j h) (fuel := 64) rfl]
    rfl

/-- In particular, the two truncated divisions are separate, checked operations. -/
def price (g : Grid) (w : Record) : Price → Option Int
  | .zero => narrow 0
  | .two => narrow 2
  | .first => narrow w.first
  | .last => narrow w.last
  | .spacing => narrow g.spacing
  | .sub a b => do narrow ((← price g w a) - (← price g w b))
  | .add a b => do narrow ((← price g w a) + (← price g w b))
  | .mul a b => do narrow ((← price g w a) * (← price g w b))
  | .div a b => do
    let x ← price g w a
    let y ← price g w b
    if y = 0 then none else narrow (x.tdiv y)

structure Prices (g : Grid) : Prop where
  grid : legal g
  upper : g.upper ≤ limit
  spacing : g.spacing ≤ limit

/-- Zero-volume ties can move the last endpoint while first remains zero. -/
structure Endpoints (g : Grid) (tick : Nat) (w : Record) : Prop where
  order : w.first ≤ w.last
  high : w.last ≤ tick
  positive : 0 < w.matched → g.lower ≤ w.first

theorem ranked {tick : Nat} (h : Endpoints g tick w) (lo : g.lower ≤ tick) (v : Totals) :
    Endpoints g tick (update w tick v) := by
  obtain ⟨a,b,d⟩ := h
  unfold update
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => lo⟩
  split
  · exact ⟨Nat.le_trans a b, Nat.le_refl _, d⟩
  exact ⟨a,b,d⟩

theorem interval (config : Prices g) (ends : Endpoints g g.upper w) :
    let d := w.last - w.first
    let k := d / g.spacing
    let half := k / 2
    d ≤ limit ∧ k ≤ d ∧ half ≤ k ∧ half * g.spacing ≤ d ∧
    w.first + half * g.spacing ≤ w.last ∧ w.last ≤ limit := by
  have a := ends.order
  have b := Nat.le_trans ends.high config.upper
  have q := Nat.div_le_self (w.last - w.first) g.spacing
  have r := Nat.div_le_self ((w.last - w.first) / g.spacing) 2
  have mul := Nat.le_trans (Nat.mul_le_mul_right g.spacing r)
    (Nat.div_mul_le_self (w.last - w.first) g.spacing)
  dsimp
  omega

theorem prices_exact (config : Prices g) (ends : Endpoints g g.upper w) :
    price g w steps = some (steps.eval g w) ∧
    price g w midpoint = some (midpoint.eval g w) := by
  obtain ⟨d,k,half,mul,mid,last⟩ := interval config ends
  have first := Nat.le_trans ends.order last
  have step := config.grid.2.2.1
  have pos : (g.spacing : Int) ≠ 0 := by omega
  have two : narrow 2 = some 2 := by decide +kernel
  have sub : narrow ((w.last : Int) - w.first) = some ((w.last : Int) - w.first) := by
    rw [← Int.natCast_sub ends.order]
    exact fits d
  let diff := (w.last : Int) - w.first
  let count := diff.tdiv g.spacing
  let jump := count.tdiv 2
  have q : count = (((w.last - w.first) / g.spacing : Nat) : Int) := by
    rw [Int.ofNat_tdiv, Int.natCast_sub ends.order]
  have r : jump = (((w.last - w.first) / g.spacing / 2 : Nat) : Int) := by
    rw [Int.ofNat_tdiv, ← q]
    rfl
  have quotient : narrow count = some count := by rw [q]; exact fits (Nat.le_trans k d)
  have delta : narrow jump = some jump := by rw [r]; exact fits (by omega)
  have safeSteps : price g w steps = some (steps.eval g w) := by
    simp only [steps,price,Price.eval,fits first,fits last,fits config.spacing,sub,bind,
      Option.bind,pos,ite_false,two,Int.reduceEq]
    change (do
      let x ← narrow count
      if (2 : Int) = 0 then none else narrow (x.tdiv 2)) = some jump
    rw [quotient]
    exact delta
  refine ⟨safeSteps, ?_⟩
  have prod : narrow (jump * g.spacing) = some (jump * g.spacing) := by
    rw [r, ← Int.natCast_mul]
    exact fits (by omega)
  have total : narrow (w.first + jump * g.spacing) = some (w.first + jump * g.spacing) := by
    rw [r, ← Int.natCast_mul, ← Int.natCast_add]
    exact fits (by omega)
  simp only [midpoint,price,safeSteps,fits first,fits config.spacing,bind,Option.bind]
  change (narrow (jump * g.spacing)).bind (fun y => narrow (w.first + y)) = _
  rw [prod]
  exact total

abbrev Reader := Nat → Option (Except Cause Totals)

-- Evaluate the symbolic finish tree computed from the instruction image.
-- A failed price check is distinct from a fault returned by totals_at_tick.
def tree (read : Reader) (g : Grid) (w : Record) :
    AuctionFinish.Tree → Totals → Option (Except Cause Epoch)
  | .output p m b a, v => do
    let value ← price g w p
    return .ok (AuctionClose.Cache.store g value.toNat (m.eval w v) (b.eval w v,a.eval w v))
  | .totals p k, _ => do
    let value ← price g w p
    match ← read value.toNat with
    | .error f => return .error f
    | .ok v => tree read g w k v
  | .equal a b y n, v =>
    if a.eval w v = b.eval w v then tree read g w y v else tree read g w n v
  | .greater a b y n, v => do
    if (← price g w a) > (← price g w b) then tree read g w y v else tree read g w n v

def checkedFinish (read : Reader) (g : Grid) (w : Record) := do
  let code ← AuctionFinish.trace AuctionFinish.program AuctionFinish.start 160
  tree read g w code ⟨0,0,0⟩

theorem finish_exact (read : AuctionFinish.Reader) (config : Prices g)
    (ends : Endpoints g g.upper w) :
    checkedFinish (some ∘ read) g w = some (finish read g w) := by
  rw [← AuctionFinish.linked]
  obtain ⟨step,mid⟩ := prices_exact config ends
  have first := fits (Nat.le_trans ends.order (Nat.le_trans ends.high config.upper))
  have zero : narrow 0 = some 0 := by decide +kernel
  simp only [checkedFinish,AuctionFinish.run,AuctionFinish.shape,AuctionFinish.expected,
    AuctionFinish.fallback,AuctionFinish.Tree.eval,tree,price,step,mid,zero,first,
    Function.comp_apply,bind,Option.bind,Option.map,pure,Pure.pure]
  cases read (midpoint.eval g w).toNat <;> simp only [Except.bind,apply_ite some] <;> rfl

def checkedSweep (read : Reader) (g : Grid) :
    Nat → Nat → Nat → Record → Option (Except Cause Record)
  | 0, _, _, w => some (.ok w)
  | k+1, i, tick, w => do
    if tick > g.upper then return .ok w
    match ← read tick with
    | .error f => return .error f
    | .ok v =>
      let best := update w tick v
      if tick = g.upper then return .ok best
      let next ← nat (tick + g.spacing)
      checkedSweep read g k (← nat (i+1)) next best

structure AtTick (g : Grid) (tick : Nat) : Prop where
  low : g.lower ≤ tick
  high : tick ≤ g.upper
  aligned : g.spacing ∣ g.upper - tick

theorem next_tick {tick : Nat} (here : AtTick g tick) (more : tick ≠ g.upper) :
    AtTick g (tick + g.spacing) := by
  have old := here.high
  have size := Nat.le_of_dvd (show 0 < g.upper - tick by omega) here.aligned
  refine ⟨Nat.le_trans here.low (Nat.le_add_right _ _),by omega,?_⟩
  rw [← Nat.sub_sub]
  exact Nat.dvd_sub here.aligned (Nat.dvd_refl _)

theorem Endpoints.later {tick next : Nat} (ends : Endpoints g tick w) (le : tick ≤ next) :
    Endpoints g next w := ⟨ends.order,Nat.le_trans ends.high le,ends.positive⟩

theorem sweep_exact {tick : Nat} (read : AuctionFinish.Reader) (config : Prices g)
    (here : AtTick g tick) (ends : Endpoints g tick w) (budget : i+fuel = 64) :
    checkedSweep (some ∘ read) g fuel i tick w = some (sweep read g fuel tick w) ∧
      ∀ r, sweep read g fuel tick w = .ok r → Endpoints g g.upper r := by
  induction fuel generalizing i tick w with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro r h
    cases h
    exact ends.later here.high
  | succ k ih =>
    have room := literal
    have off : i+1 ≤ limit := by omega
    have same := Nat.not_lt.mpr here.high
    rw [checkedSweep, sweep]
    simp only [same,ite_false, Function.comp_apply,bind,Option.bind]
    cases read tick with
    | error f => exact ⟨rfl, by simp [Except.bind]⟩
    | ok v =>
      have ok := ranked ends here.low v
      simp only [Except.bind]
      by_cases final : tick = g.upper
      · simp only [final,ite_true,Except.ok.injEq]
        have finalEnd := ok.later here.high
        rw [final] at finalEnd
        exact ⟨rfl, fun r h => h ▸ finalEnd⟩
      · have next := next_tick here final
        simp only [final,ite_false,nat_ok off,nat_ok (Nat.le_trans next.high config.upper)]
        exact ih next (ok.later (Nat.le_add_right _ _)) (by omega)

def checkedGrid (t : Table) (side : Side) (key stop : Nat) (g : Grid) :
    Option (Except Cause Epoch) := do
  let read := fun tick => checkedTotals t side key stop (blank g tick)
  match ← checkedSweep read g 64 0 g.lower ⟨0,0,0,0,0,0⟩ with
  | .error f => return .error f
  | .ok w => checkedFinish read g w

theorem exact_result (t : Table) (side : Side) (key : Nat)
    (config : Prices g) (next : stop ≤ limit) (starts : ∀ j, t.first = some j → j ≤ stop) :
    checkedGrid t side key stop g = some (clearing t side key stop g) := by
  let read := fun tick => totals t side key stop (blank g tick)
  have same : (fun tick => checkedTotals t side key stop (blank g tick)) = some ∘ read :=
    funext fun _ => totals_exact _ _ _ _ next starts
  have here : AtTick g g.lower :=
    ⟨Nat.le_refl _,config.grid.2.1,Nat.dvd_of_mod_eq_zero config.grid.2.2.2.1⟩
  let zero : Record := ⟨0,0,0,0,0,0⟩
  have start : Endpoints g g.lower zero := ⟨Nat.le_refl _,Nat.zero_le _,by simp [zero]⟩
  obtain ⟨checked, ok⟩ := sweep_exact (i := 0) (fuel := 64) read config here start rfl
  unfold checkedGrid
  rw [same]
  change (checkedSweep (some ∘ read) g 64 0 g.lower zero).bind _ =
    some ((sweep read g 64 g.lower zero).bind (finish read g))
  rw [checked]
  cases h : sweep read g 64 g.lower zero with
  | error f => rfl
  | ok w =>
    simp only [Option.bind,Except.bind]
    exact finish_exact read config (ok w h)

theorem linked {image : AuctionGrid.Image} {out : Except Cause Epoch}
    (config : Prices g) (next : image.stop ≤ limit)
    (starts : ∀ j, image.table.first = some j → j ≤ image.stop) :
    checkedGrid image.table image.side image.key image.stop g = some out ↔
      AuctionGrid.Executes image g out := by
  rw [exact_result _ _ _ config next starts,Option.some.injEq,
    AuctionGrid.exact_result config.grid.1 config.grid.2.2.1]

/-- The only integer-width assumptions at a reachable close are for three stored
    inputs. In particular neither first + 63 nor upper + spacing must fit. -/
theorem winner (history : AuctionBook.Reachable p c before b locked)
    (indexed : Indexed t c b []) (upper : c.grid.upper ≤ limit)
    (step : c.grid.spacing ≤ limit) (next : nextIndex c b ≤ limit) :
    checkedGrid t (AuctionErrors.Projection.encode t) c.epoch (nextIndex c b) c.grid =
      some (.ok (compute c.grid (slots b))) := by
  let ok := fun _ : Nat => false
  let image := AuctionGrid.snapshot t c b ok ⟨ok,ok,ok⟩
  have config : Prices c.grid := ⟨(AuctionBook.safe history).grid,upper,step⟩
  have starts : ∀ j, t.first = some j → j ≤ nextIndex c b := by
    intro j h
    rw [indexed.first, Option.some.injEq] at h
    subst j
    exact Nat.le_add_right _ _
  apply (linked (image := image) config next starts).mpr
  exact (AuctionGrid.winner history indexed _).mpr rfl

-- Settlement reads all preceding names and the target itself. It does not
-- calculate a one-past address after finding that target.
open AuctionSettlement.Projection (prior)

def checkedScan (t : Table) (key id : Nat) (e : Epoch) (bid : Bool) (first : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | k+1, offset, acc => do
    let j ← nat (first + offset)
    let name ← t.name j
    if name = id then return acc
    guard (t.epoch name = some key)
    checkedScan t key id e bid first k (← nat (offset+1))
      (acc + AuctionScan.contribution e bid (t.slot name))

theorem prefix_exact {key id acc : Nat} {xs : List AuctionSettlement.Slot}
    {e : Epoch} {bid : Bool} (seen : AuctionScan.Before t key id (first+i) xs)
    (budget : i+fuel = 64) (small : xs.length < fuel) (fits : first+i+xs.length ≤ limit) :
    checkedScan t key id e bid first fuel i acc = some (acc + prior e bid xs) := by
  induction fuel generalizing xs i acc with
  | zero => omega
  | succ k ih =>
    rw [checkedScan, nat_ok (show first+i ≤ limit by omega)]
    cases seen with
    | here hit => simp [hit,prior]
    | @next _ name rest hit ne valid tail =>
      have := literal
      simp only [List.length_cons] at small fits
      rw [Nat.add_assoc] at tail
      have suffix := ih (acc := acc + AuctionScan.contribution e bid (t.slot name)) tail
        (by omega) (by omega) (by omega)
      simpa [hit,ne,valid,guard,nat_ok (show i+1 ≤ limit by omega),
        AuctionScan.contribution,Nat.add_assoc,prior] using suffix

theorem settlement {paid : List Nat} {id : Nat} {o : Row n} {e : Epoch} {bid : Bool}
    (history : AuctionBook.Reachable p c before b locked)
    (indexed : Indexed t c b paid) (hit : AuctionEpoch.target b paid id = some (o,i))
    (next : nextIndex c b ≤ limit) :
    (t.first.bind fun j => checkedScan t c.epoch id e bid j 64 0 0) =
      some (prior e bid ((b.rows.take i).map (AuctionEpoch.current paid))) := by
  obtain ⟨j,pre,firstAt,seen,small,result⟩ := AuctionScan.exact_lookup.mp
    (AuctionScan.located (e := e) (bid := bid) history indexed hit)
  rw [indexed.first, Option.some.injEq] at firstAt
  subst j
  -- No search can pass the physical target even if unrelated fields are stale.
  have fixed : pre.length ≤ i := by
    obtain ⟨read,live,_⟩ := AuctionEpoch.selected hit
    obtain ⟨_,same,l,r,split,size,_⟩ := AuctionBook.locate history read live
    have found : t.name (c.first+i) = some id := by
      have idx : b.rows[i]? = some o := by rw [split,← size]; simp
      exact same ▸ (indexed.rows i o idx).1
    suffices ∀ k, AuctionScan.Before t c.epoch id (c.first+k) pre →
        k ≤ i → k + pre.length ≤ i from by simpa using this 0 seen (Nat.zero_le _)
    clear result small seen
    induction pre with
    | nil => exact fun _ _ h => h
    | cons x xs ih =>
      intro k chain le
      cases chain with
      | @next _ name _ hit ne _ tail =>
        have diff : k ≠ i := by
          intro eq
          rw [eq,found] at hit
          exact ne (Option.some.inj hit).symm
        rw [Nat.add_assoc] at tail
        have := ih _ tail (by omega)
        simp; omega
  have last : i < b.rows.length := by
    obtain ⟨read,live,_⟩ := AuctionEpoch.selected hit
    obtain ⟨_,_,l,r,split,size,_⟩ := AuctionBook.locate history read live
    rw [split,List.length_append,List.length_cons]
    omega
  unfold nextIndex at next
  rw [indexed.first,result]
  have scanned := prefix_exact (first := c.first) (i := 0) (acc := 0) (fuel := 64)
    (e := e) (bid := bid) seen rfl small (by omega)
  simpa only [Option.bind,Nat.zero_add] using scanned

-- Opening and changing an order book. Count arithmetic is also safe on a
-- rejected configuration reaching the tick-count guard.
def GridChecks (g : Grid) :=
  0 < g.lower ∧ g.lower ≤ g.upper ∧ 0 < g.spacing ∧
  g.upper - g.lower ≤ limit ∧ (g.upper - g.lower) % g.spacing ≤ limit ∧
  (g.upper - g.lower) / g.spacing ≤ limit ∧ AuctionClose.Projection.count g ≤ limit

theorem configuration (low : 0 < g.lower) (ordered : g.lower ≤ g.upper)
    (space : 0 < g.spacing) (high : g.upper ≤ limit) : GridChecks g := by
  have q := Nat.div_le_self (g.upper - g.lower) g.spacing
  have r := Nat.mod_le (g.upper - g.lower) g.spacing
  unfold GridChecks AuctionClose.Projection.count
  omega

theorem limit_tick {x : Nat} (config : Prices g) (low : g.lower ≤ x) (high : x ≤ g.upper) :
    0 < g.spacing ∧ g.lower ≤ x ∧ x - g.lower ≤ limit ∧
    (x - g.lower) % g.spacing ≤ limit := by
  have := config.upper
  have := Nat.mod_le (x - g.lower) g.spacing
  exact ⟨config.grid.2.2.1,low,by omega,by omega⟩

open AuctionBook.Projection (submit cancel release write configure)
variable {b' : Book n} {after : Ledger.State n} {auth : Ledger.Admit n}
    {caller : Fin n} {paused : Bool} {now id side amount x : Nat}

theorem placement (ok : submit p c auth locked b caller paused now id side amount x =
    some (b',after)) :
    c.grid.lower ≤ x ∧ x ≤ c.grid.upper ∧ b.active < c.cap ∧
      nextIndex c b' = if b.free = [] then nextIndex c b + 1 else nextIndex c b := by
  unfold submit at ok
  split at ok
  · rename_i guard
    obtain ⟨_,_,_,_,low,high,_,_,_,room,_⟩ := guard
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    refine ⟨low,high,room,?_⟩
    cases stack : b.free <;>
      simp [AuctionBook.Projection.insert,stack,write,nextIndex,Nat.add_assoc]
  · contradiction

/-- The exact extra condition for a new append. A representable next pointer
    at the maximum value still allows reuse of a free slot. -/
theorem append_iff (ok : submit p c auth locked b caller paused now id side amount x =
    some (b',after)) (next : nextIndex c b ≤ limit) :
    nextIndex c b' ≤ limit ↔ b.free ≠ [] ∨ nextIndex c b < limit := by
  rw [(placement ok).2.2.2]
  split <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,false_or,true_or] <;> omega

theorem revocation (history : AuctionBook.Reachable p c before b locked)
    (ok : cancel p c auth locked b caller now id = some (b',after)) :
    nextIndex c b' = nextIndex c b ∧ 0 < b.active := by
  unfold cancel at ok
  cases read : b.lookup id with
  | none => simp [read] at ok
  | some pair =>
    obtain ⟨o,j⟩ := pair
    simp only [read,bind,Option.bind] at ok
    split at ok
    · rename_i guard
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      refine ⟨by simp [nextIndex,release,write],Nat.pos_of_ne_zero ?_⟩
      intro zero
      have vacant := (AuctionBook.empty history).mp zero
      obtain ⟨_,_,l,r,_,_,_,atRow⟩ := AuctionBook.locate history read guard.2.1
      simp [atRow,guard.2.1] at vacant
    · contradiction

def PlaceChecks (c : Config) (b : Book n) (x : Nat) :=
  (0 < c.grid.spacing ∧ c.grid.lower ≤ x ∧ x - c.grid.lower ≤ limit ∧
    (x-c.grid.lower) % c.grid.spacing ≤ limit) ∧
  b.active + 1 ≤ limit ∧
  if b.free = [] then nextIndex c b + 1 ≤ limit else
    1 ≤ b.free.length ∧ b.free.length ≤ limit ∧ b.free.length - 1 ≤ limit

def CancelChecks (b : Book n) :=
  1 ≤ b.active ∧ b.active ≤ limit ∧ b.active - 1 ≤ limit ∧ b.free.length + 1 ≤ limit

/-- An exact order book history, annotated with all integer preconditions
    for each committed state change. -/
inductive Checked (p : Pool n) (c : Config) (before : Ledger.State n) :
    Book n → Ledger.State n → Prop
  | start {owner caller : Fin n} {paused : Bool} {previous status now : Nat} {b : Book n} :
      configure c owner caller paused previous status now = some b →
      GridChecks c.grid → c.first ≤ limit → Checked p c before b before
  | place {b b' : Book n} {s t : Ledger.State n} {auth : Ledger.Admit n} {caller : Fin n}
      {paused : Bool} {now id side amount x : Nat} :
      Checked p c before b s →
      submit p c auth s b caller paused now id side amount x = some (b',t) →
      PlaceChecks c b x → Checked p c before b' t
  | revoke {b b' : Book n} {s t : Ledger.State n} {auth : Ledger.Admit n}
      {caller : Fin n} {now id : Nat} :
      Checked p c before b s → cancel p c auth s b caller now id = some (b',t) →
      CancelChecks b → Checked p c before b' t

theorem checked (history : AuctionBook.Reachable p c before b locked)
    (upper : c.grid.upper ≤ limit) (step : c.grid.spacing ≤ limit)
    (next : nextIndex c b ≤ limit) : Checked p c before b locked := by
  have := literal
  have g := (AuctionBook.safe history).grid
  induction history with
  | openEpoch ok =>
    exact .start ok (configuration g.1 g.2.1 g.2.2.1 upper)
      (Nat.le_trans (Nat.le_add_right _ _) next)
  | @place old _ _ _ _ _ _ _ _ _ _ _ prev ok ih =>
    obtain ⟨low,high,room,bound⟩ := placement ok
    rw [bound] at next
    have size := (AuctionBook.safe prev).cap
    have span := (AuctionBook.safe prev).counts.span
    have cap := (AuctionBook.safe prev).counts.bound
    have earlier : nextIndex c old ≤ limit := by split at next <;> omega
    refine .place (ih earlier) ok ⟨limit_tick ⟨g,upper,step⟩ low high,by omega,?_⟩
    split
    · rename_i empty
      simpa [empty] using next
    · rename_i free
      have nonzero := List.length_pos_iff.mpr free
      omega
  | revoke prev ok ih =>
    obtain ⟨same,live⟩ := revocation prev ok
    have span := (AuctionBook.safe prev).counts.span
    have cap := (AuctionBook.safe prev).counts.bound
    have size := (AuctionBook.safe prev).cap
    exact .revoke (ih (same ▸ next)) ok (by unfold CancelChecks; omega)

theorem checked_iff (upper : c.grid.upper ≤ limit) (step : c.grid.spacing ≤ limit) :
    Checked p c before b locked ↔
      AuctionBook.Reachable p c before b locked ∧ nextIndex c b ≤ limit := by
  constructor
  · intro path
    induction path with
    | start ok _ representable =>
      refine ⟨.openEpoch ok,?_⟩
      unfold configure at ok
      split at ok
      · cases ok; exact representable
      · cases ok
    | place _ ok checks ih =>
      refine ⟨.place ih.1 ok,?_⟩
      have branch := checks.2.2
      rw [(placement ok).2.2.2]
      split
      · rename_i fresh
        rw [ite_eq_left fresh] at branch
        exact branch
      · exact ih.2
    | revoke _ ok _ ih =>
      refine ⟨.revoke ih.1 ok,?_⟩
      rw [(revocation ih.1 ok).1]
      exact ih.2
  · exact fun h => checked h.1 upper step h.2

end SoraSwap.AuctionInt

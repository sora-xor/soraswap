import SoraSwap.SwapArithmetic
import SoraSwap.IndexedSwap
import SoraSwap.Reserves

/-!
DLMM swap_plan and swap_direction, from the pool snapshot to custody.
Use directed coordinates (negate IDs, links and active cursor for base input).
Assume BinIndex.Valid for these links, with membership exactly the price cache
and the sentinel standing for a missing neighbor. Read prices, reserves, scales,
fee and initial fallback from one unchanged snapshot. Prices are positive.
Arithmetic and VM rounding must realize the representable scale-28 and scale-12
operations below. We model successful, atomic execution with admitted Ledger
transfers on the direction's distinct assets. Fee credits here are the arguments
to credit_bin_fee. Their distribution and the host's admission checks are separate.
-/
namespace SoraSwap.SwapExecution
open SwapArithmetic SwapArithmetic.Projection IndexedSwap

structure Pool where
  cfg : Config
  read : Int → Snapshot
  ids : List Int
  active : Int
  step : Int → Int
  initial : Nat
  positive : 0 < initial
  impactCap : Nat
  limit : Nat
  bounds : 0 < limit ∧ limit ≤ 64

def Pool.book (p : Pool) := bin p.cfg ∘ p.read

def Pool.start (p : Pool) :=
  if p.active ∈ p.ids then (p.read p.active).price else p.initial

def difference (x y : Nat) := (x - y) + (y - x)

/-- Absolute price difference divided by the original price, rounded up
first at twelve decimal places and then in whole basis points. -/
def impact (start price : Nat) :=
  Pricing.up (Pricing.up (difference price start * 10^12) start * 10000) (10^12)

def Pool.allowed (p : Pool) (k : Int) :=
  decide (p.impactCap = 0 ∨ impact p.start (p.read k).price ≤ p.impactCap)

theorem impact_exact (p : Pool) (k : Int) :
    p.allowed k = true ↔ p.impactCap = 0 ∨
      difference (p.read k).price p.start * 10000 ≤ p.impactCap * p.start := by
  have pos : 0 < p.start := by
    unfold Pool.start
    split
    · exact (p.read _).positive
    · exact p.positive
  rw [Pool.allowed, decide_eq_true_eq]
  exact or_congr_right (Reserves.Options.utilisation_threshold (difference (p.read k).price p.start)
    p.start p.impactCap pos)

/-- The linked candidate list ends at the sentinel. The remaining visit
budget counts even empty bins. A price break excludes the current bin. -/
def scan (p : Pool) : Nat → List Int → Nat → List Int
  | 0, _, _ | _, [], _ => []
  | n+1, k :: ks, amount =>
    if p.allowed k then
      let c := p.cfg
      let b := p.read k
      let (gross, paid) := offer c b amount
      let left := if 0 < gross ∧ 0 < paid then amount - gross else amount
      let payable := available (reserveOut c b) (floorOut c) (outputTick c)
      k :: (if left = 0 ∨ paid < payable then [] else scan p n ks left)
    else []

def keys (p : Pool) (amount : Nat) :=
  scan p p.limit (BinIndex.candidates p.ids p.active p.step) amount

private theorem payable_eq (c : Config) (b : Snapshot) :
    available (reserveOut c b) (floorOut c) (outputTick c) =
      (bin c b).available * outputTick c := by
  by_cases h : reserveOut c b ≤ floorOut c
  · simp [available, bin, h, Nat.sub_eq_zero_of_le h]
  · simp [available, bin, h, Pricing.down]

private theorem positive_mul {x t : Nat} (h : 0 < t) : 0 < x * t ↔ 0 < x := by
  simp [Nat.pos_iff_ne_zero, Nat.mul_eq_zero, Nat.ne_of_gt h]

private theorem lt_mul {x y t : Nat} (h : 0 < t) : x * t < y * t ↔ x < y := by
  rw [← Nat.not_le, Nat.mul_le_mul_right_iff h, Nat.not_le]

private theorem zero_mul {x t : Nat} (h : 0 < t) : x * t = 0 ↔ x = 0 := by
  simp [Nat.mul_eq_zero, Nat.ne_of_gt h]

theorem scan_refines (p : Pool) (limit : Nat) (ks : List Int) (g : Nat) :
    scan p limit ks (g * inputTick p.cfg) =
      visits p.book p.allowed (ks.take limit) g := by
  induction limit generalizing ks g with
  | zero => simp [scan, visits]
  | succ n ih =>
    cases ks with
    | nil => simp [scan, visits]
    | cons k ks =>
      simp only [scan, List.take_succ_cons, visits, offer_refines, payable_eq,
        Pool.book, Function.comp_apply]
      cases Bins.offer (bin p.cfg (p.read k)) g with
      | mk used paid =>
        obtain ⟨hi, ho⟩ := ticks p.cfg
        simp only [positive_mul hi, positive_mul ho, ← Nat.sub_mul, lt_mul ho]
        by_cases good : 0 < used ∧ 0 < paid <;>
          simp only [good, and_self, ite_true, ite_false, zero_mul hi, ih] <;> rfl

theorem schedule_refines (p : Pool) (g : Nat) :
    keys p (g * inputTick p.cfg) =
      schedule p.book p.allowed p.limit g p.ids p.active p.step :=
  scan_refines p _ _ _

/-- The three writes recorded for a traded bin, computed against the
original snapshot, in the order of fields in swap_plan's fill tuple. -/
structure Write where
  key : Int
  base : Nat
  quoteReserve : Nat
  fee : Nat

def record (p : Pool) (k : Int) (gross paid : Nat) : Write :=
  let c := p.cfg
  let net := adjusted c gross
  let nextIn := reserveIn c (p.read k) + net
  let nextOut := reserveOut c (p.read k) - paid
  ⟨k, if c.baseInput then nextIn else nextOut, if c.baseInput then nextOut else nextIn,
    gross - net⟩

def writes (p : Pool) : List Int → Nat → List Write
  | [], _ => []
  | k :: ks, amount =>
    let (used, paid) := offer p.cfg (p.read k) amount
    if 0 < used ∧ 0 < paid then
      record p k used paid :: writes p ks (amount - used)
    else writes p ks amount

def fromFill (p : Pool) (f : Fill) :=
  record p f.key (f.gross * inputTick p.cfg) (f.out * outputTick p.cfg)

theorem writes_refine (p : Pool) (ks : List Int) (g : Nat) :
    writes p ks (g * inputTick p.cfg) = (receipts p.book ks g).map (fromFill p) := by
  induction ks generalizing g with
  | nil => rfl
  | cons k ks ih =>
    rw [writes, receipts, offer_refines, Pool.book, Function.comp_apply]
    cases Bins.offer (bin p.cfg (p.read k)) g with
    | mk used paid =>
      simp only [positive_mul (ticks p.cfg).1, positive_mul (ticks p.cfg).2, ← Nat.sub_mul]
      split <;> rw [ih] <;> rfl

/-- Replay the writes in order at an arbitrary key. A later write would
overwrite a preceding one if the traversal permitted a second visit. -/
def replay (k : Int) : List Write → Snapshot → Snapshot
  | [], b => b
  | w :: ws, b =>
    replay k ws (if w.key = k then { b with base := w.base, quoteReserve := w.quoteReserve } else b)

theorem unchanged {k : Int} {ws : List Write} (absent : k ∉ ws.map Write.key) (b : Snapshot) :
    replay k ws b = b := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [replay, ite_eq_right (Ne.symm absent.1), ih absent.2]

theorem applied {ws : List Write} (unique : (ws.map Write.key).Nodup)
    {w : Write} (mem : w ∈ ws) (b : Snapshot) :
    replay w.key ws b = { b with base := w.base, quoteReserve := w.quoteReserve } := by
  induction ws with
  | nil => contradiction
  | cons first tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl|later
    · rw [replay, ite_eq_left rfl, unchanged fresh]
    · have different : first.key ≠ w.key := by
        intro eq
        exact fresh (eq ▸ List.mem_map_of_mem (f := Write.key) later)
      rw [replay, ite_eq_right different, ih rest later]

private theorem origin {p : Pool} {ks : List Int} {g : Nat} {f : Fill}
    (mem : f ∈ receipts p.book ks g) :
    ∃ n, Bins.offer (p.book f.key) n = (f.gross, f.out) := by
  induction ks generalizing g with
  | nil => contradiction
  | cons k ks ih =>
    rw [receipts] at mem
    cases eq : Bins.offer (p.book k) g with
    | mk u v =>
      rw [eq] at mem
      dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨g, eq⟩
        · exact ih later
      · exact ih mem

def posted (p : Pool) (amount : Nat) := writes p (keys p amount) amount

def postBin (p : Pool) (amount : Nat) (k : Int) :=
  replay k (posted p amount) (p.read k)

def Effects (p : Pool) (amount : Nat) (f : Fill) : Prop :=
  let c := p.cfg
  let old := p.read f.key
  let new := postBin p amount f.key
  let net := deposit p.book f
  let paid := f.out * outputTick c
  let gross := f.gross * inputTick c
  f.key ∈ p.ids ∧ 0 < gross ∧ 0 < paid ∧
    (p.impactCap = 0 ∨ difference old.price p.start * 10000 ≤ p.impactCap * p.start) ∧
    new.price = old.price ∧ reserveIn c new = reserveIn c old + net ∧
    reserveOut c new + paid = reserveOut c old ∧
    net + (fromFill p f).fee = gross ∧ paid ≤ output c old gross ∧
    (0 < c.liquidityCap → reserveIn c new ≤ max c.liquidityCap (reserveIn c old)) ∧
    min (floorOut c) (reserveOut c old) ≤ reserveOut c new

theorem recorded_fee (p : Pool) (f : Fill) : (fromFill p f).fee = charge p.book f := by
  simp only [fromFill, record, fee_refines p.cfg (p.read f.key)]
  rfl

private theorem effects {p : Pool} {g : Nat} {f : Fill}
    (unique : ((posted p (g * inputTick p.cfg)).map Write.key).Nodup)
    (mem : f ∈ receipts p.book (keys p (g * inputTick p.cfg)) g)
    (safe : f.key ∈ p.ids ∧ p.allowed f.key = true ∧ Safe p.book f) :
    Effects p (g * inputTick p.cfg) f := by
  have recorded : fromFill p f ∈ posted p (g * inputTick p.cfg) := by
    rw [posted, writes_refine]
    exact List.mem_map_of_mem mem
  obtain ⟨n,eq⟩ := origin mem
  have guard := reserve_guard p.cfg (p.read f.key) n
  change Bins.offer (bin p.cfg (p.read f.key)) n = _ at eq
  rw [offer_refines, eq] at guard
  dsimp only at guard
  obtain ⟨_,quote,splitFee,cap,floor,exactOut⟩ := guard
  obtain ⟨live,allowed,pos,positive,_⟩ := safe
  refine ⟨live, Nat.mul_pos pos (ticks p.cfg).1, Nat.mul_pos positive (ticks p.cfg).2,
    (impact_exact p _).mp allowed, ?_⟩
  have new := applied unique recorded (p.read f.key)
  change postBin p (g * inputTick p.cfg) f.key = _ at new
  have net : deposit p.book f = adjusted p.cfg (f.gross * inputTick p.cfg) :=
    (fee_refines p.cfg (p.read f.key) f.gross).symm
  rw [new, net]
  cases direction : p.cfg.baseInput <;>
    simp only [fromFill, record, reserveIn, reserveOut, direction, Bool.false_eq_true, ite_true,
      ite_false] at * <;>
    exact ⟨trivial, trivial, exactOut, splitFee, quote, cap, floor⟩

def execute (p : Pool) (amount minOut : Nat) (full : Bool) :=
  run p.cfg ((keys p amount).map p.read) amount minOut full

def fills (p : Pool) (amount : Nat) :=
  receipts p.book (keys p amount) (amount / inputTick p.cfg)

/-- Measure actual reserve changes over all written keys, each counted once. -/
def deposits (p : Pool) (amount : Nat) :=
  ((posted p amount).map fun w =>
    reserveIn p.cfg (postBin p amount w.key) - reserveIn p.cfg (p.read w.key)).sum

def withdrawals (p : Pool) (amount : Nat) :=
  ((posted p amount).map fun w =>
    reserveOut p.cfg (p.read w.key) - reserveOut p.cfg (postBin p amount w.key)).sum

def fees (p : Pool) (amount : Nat) := ((posted p amount).map Write.fee).sum

private theorem changes (p : Pool) (ws : List Write) (fs : List Fill) (after : Int → Snapshot)
    (recorded : ws = fs.map (fromFill p))
    (each : ∀ f ∈ fs,
      reserveIn p.cfg (after f.key) = reserveIn p.cfg (p.read f.key) + deposit p.book f ∧
      reserveOut p.cfg (after f.key) + f.out * outputTick p.cfg = reserveOut p.cfg (p.read f.key)) :
    (ws.map fun w => reserveIn p.cfg (after w.key) - reserveIn p.cfg (p.read w.key)).sum =
      (fs.map (deposit p.book)).sum ∧
    (ws.map fun w => reserveOut p.cfg (p.read w.key) - reserveOut p.cfg (after w.key)).sum =
      (fs.map Fill.out).sum * outputTick p.cfg ∧
    (ws.map Write.fee).sum = (fs.map (charge p.book)).sum := by
  subst ws
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨inTail, outTail, feeTail⟩ := ih (fun g hg => each g (List.mem_cons_of_mem _ hg))
    obtain ⟨inc, dec⟩ := each f (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, inTail, outTail, feeTail, Nat.add_mul,
      recorded_fee, show (fromFill p f).key = f.key by rfl, inc, ← dec, Nat.add_sub_cancel_left,
      and_self]

theorem totals {p : Pool} {amount : Nat} {fs : List Fill}
    (recorded : posted p amount = fs.map (fromFill p))
    (each : ∀ f ∈ fs, Effects p amount f) :
    deposits p amount = (fs.map (deposit p.book)).sum ∧
    withdrawals p amount = (fs.map Fill.out).sum * outputTick p.cfg ∧
    fees p amount = (fs.map (charge p.book)).sum := by
  exact changes p _ fs (postBin p amount) recorded fun f hf =>
    ⟨(each f hf).2.2.2.2.2.1, (each f hf).2.2.2.2.2.2.1⟩

structure Report (p : Pool) (amount minOut used paid : Nat) (full : Bool) : Prop where
  debit : 0 < used ∧ used ≤ amount ∧ (full = true → used = amount)
  output : 0 < paid ∧ minOut ≤ paid
  visitBound : (keys p amount).length ≤ p.limit
  records : posted p amount = (fills p amount).map (fromFill p)
  capacity : (posted p amount).length ≤ 64
  unique : ((posted p amount).map Write.key).Nodup
  ordered : ((posted p amount).map Write.key).Pairwise (· < ·)
  cursor : ∃ k, ((posted p amount).map Write.key).getLast? = some k ∧ BinIndex.Valid p.ids k p.step
  updates : ∀ f ∈ fills p amount, Effects p amount f
  untouched : ∀ k, k ∉ (posted p amount).map Write.key → postBin p amount k = p.read k
  split : deposits p amount + fees p amount = used
  paidOut : withdrawals p amount = paid

variable {p : Pool} {amount minOut used paid : Nat} {full : Bool}

theorem execution (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : execute p amount minOut full = some (used, paid)) :
    Report p amount minOut used paid full := by
  unfold execute at ok
  obtain ⟨⟨g,eq⟩,_,_,pos,le,complete,positive,slippage,_⟩ := accepted ok
  rw [Nat.mul_comm] at eq
  subst amount
  rw [run_refines, List.map_map] at ok
  obtain ⟨⟨u,v⟩,settled,pair⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  let a := g * inputTick p.cfg
  have count : (keys p a).length ≤ p.limit := by
    rw [schedule_refines, schedule]
    exact Nat.le_trans (visit_order _ _ _ _).1.length_le (List.length_take_le _ _)
  have fs : fills p a = receipts p.book (keys p a) g := by
    rw [fills, show a / inputTick p.cfg = g from Nat.mul_div_cancel _ (ticks p.cfg).1]
  have records : posted p a = (fills p a).map (fromFill p) := by
    rw [fs]
    exact writes_refine p _ _
  have ks : (posted p a).map Write.key = (fills p a).map Fill.key := by
    rw [records, List.map_map]
    rfl
  obtain ⟨_,_,_,_,_,_,cap,nodup,ordered,safe,last,_,out,credit⟩ :=
    IndexedSwap.execution (tick := inputTick p.cfg) valid (fun _ _ => rfl)
      (schedule_refines p g) fs settled
  have unique := ks.symm ▸ nodup
  have updates : ∀ f ∈ fills p a, Effects p a f := by
    intro f hf
    exact effects unique (fs ▸ hf) (safe f hf)
  obtain ⟨ins,outs,fee⟩ := totals records updates
  refine ⟨⟨pos,le,complete⟩, ⟨positive,slippage⟩, count, records, ?_, unique, ?_, ?_, updates,
    fun _ absent => unchanged absent _, ?_, ?_⟩
  · rw [records, List.length_map]
    exact cap
  · rw [ks]
    exact ordered
  · rw [ks]
    exact last
  · rw [ins,fee,credit]
  · rw [outs,out]

/-- On admission the two custody transfers reconcile exactly with the changes
in all written reserves and the credited fees. Accounts may coincide across
assets, in particular the trader may receive its own output. -/
theorem settlement {n : Nat} {s t : Ledger.State n} {auth : Ledger.Admit n}
    {src dst : Ledger.Asset} {trader vault recipient : Fin n}
    (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : execute p amount minOut full = some (used, paid))
    (different : src ≠ dst) (fromTrader : vault ≠ trader) (toRecipient : vault ≠ recipient)
    (committed : Ledger.run auth s (transfers src dst trader vault recipient used paid) = some t) :
    Report p amount minOut used paid full ∧
    t.balance src trader + used = s.balance src trader ∧
    t.balance src vault = s.balance src vault + (deposits p amount + fees p amount) ∧
    t.balance dst vault + withdrawals p amount = s.balance dst vault ∧
    t.balance dst recipient = s.balance dst recipient + paid ∧
    (∀ asset, t.supply asset = s.supply asset) ∧
    ∀ asset, asset ≠ src → asset ≠ dst → t.balance asset = s.balance asset := by
  have proof := execution valid ok
  obtain ⟨ins, outs, fee⟩ := totals proof.records proof.updates
  obtain ⟨g,aligned⟩ := (accepted ok).2.1
  rw [Nat.mul_comm] at aligned
  have credit := proof.split
  rw [ins, fee, aligned] at credit
  have out := proof.paidOut
  rw [outs] at out
  rw [aligned, ← out] at committed
  obtain ⟨vaultIn,vaultOut,debit,receipt,supply,other⟩ :=
    IndexedSwap.custody different fromTrader toRecipient rfl credit committed
  refine ⟨proof, ?_, ?_, ?_, ?_, supply, other⟩
  · rw [aligned, debit]
  · rw [ins, fee, vaultIn]
  · rw [outs, vaultOut]
  · rw [← out, receipt]

end SoraSwap.SwapExecution

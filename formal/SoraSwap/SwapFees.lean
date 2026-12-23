import SoraSwap.SwapExecution
import SoraSwap.BinLedger

/-!
Follow swap_direction through credit_bin_fee on the exact posted writes.
Each bin has two views of the same LP shares, one per asset, including
retired positions with credit. Assume BinLedger.Valid before the swap,
identical share totals and agreement with the swap's reserve snapshot.
No position, share or other pot changes intervene during the swap.
As in SwapExecution assume directed links and cache, representable
arithmetic, faithful rounding and atomic application. The code adds the
whole fee to the input pot. Growth is floored separately for each credit.
There is no separate protocol transfer or stored division remainder.
-/
namespace SoraSwap.SwapFees
open BinFees SwapExecution SwapArithmetic.Projection

abbrev Sides := Bool → BinLedger.Bin
abbrev Inventory := Int → Sides

namespace Allocation

def credit (b : BinLedger.Bin) (fee : Nat) :=
  if fee = 0 then b else
    let growth := fee * 10^28 / b.total
    { b with pot := b.pot + fee, growth := b.growth + growth }

def write (baseInput : Bool) (w : Write) (s : Sides) : Sides :=
  let base := { s true with reserve := w.base }
  let quote := { s false with reserve := w.quoteReserve }
  if baseInput then fun side => if side then credit base w.fee else quote
  else fun side => if side then base else credit quote w.fee

end Allocation

open Allocation

/-- A checkpoint never has debt ahead of the growth counter, even for
a retired slot or a new position with no shares. -/
theorem debt_bound {g pot : Nat} {ps : Book} (h : Reachable g pot ps) :
    ∀ z ∈ ps, z.debt ≤ g := by
  induction h with
  | empty => simp
  | register _ ih => simpa using ih
  | credit _ _ _ ih => exact fun z hz => Nat.le_trans (ih z hz) (Nat.le_add_right _ _)
  | change _ _ _ ih =>
    intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with left | rfl | right
    · exact ih z (List.mem_append_left _ left)
    · exact Nat.le_refl _
    · exact ih z (by simp [right])
  | claim _ _ ih =>
    intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with left | rfl | right
    · exact ih z (List.mem_append_left _ left)
    · exact Nat.le_refl _
    · exact ih z (by simp [right])

private theorem accrual (ps : Book) (g d : Nat) (ok : ∀ z ∈ ps, z.debt ≤ g) :
    owed (g + d) ps = owed g ps + supply ps * d := by
  induction ps with
  | nil => simp [owed, supply]
  | cons z ps ih =>
    have tail := ih (fun p hp => ok p (List.mem_cons_of_mem _ hp))
    have prior := ok z (List.mem_cons_self ..)
    have eq : g + d - z.debt = g - z.debt + d := by omega
    simp only [owed, supply, List.map_cons, List.sum_cons] at tail ⊢
    rw [tail, Nat.add_mul, due, due, eq, Nat.mul_add]
    omega

def remainder (b : BinLedger.Bin) (fee : Nat) := fee * scale % b.total

/-- Accounting in 10⁻⁵⁶ units before checkpoint and payout rounding. The
remainder is measured here, never carried into the next growth calculation. -/
theorem floor_exact (b : BinLedger.Bin) (fee : Nat)
    (valid : BinLedger.Valid b) (live : 0 < b.total) :
    remainder b fee < b.total ∧
    owed (b.growth + fee * scale / b.total) b.positions + remainder b fee =
      owed b.growth b.positions + fee * scale := by
  refine ⟨Nat.mod_lt _ live, ?_⟩
  rw [accrual _ _ _ (debt_bound valid.covered), ← valid.issued, Nat.add_assoc,
    remainder, Nat.div_add_mod]

theorem credit_eq (b : BinLedger.Bin) (fee : Nat) :
    credit b fee = { b with pot := b.pot + fee, growth := b.growth + fee * scale / b.total } := by
  by_cases zero : fee = 0
  · simp [credit, zero]
  · rw [credit, ite_eq_right zero, scale_value]

def replay (direction : Bool) (k : Int) : List Write → Sides → Sides
  | [], s => s
  | w :: ws, s =>
    replay direction k ws (if w.key = k then write direction w s else s)

theorem untouched {k : Int} {ws : List Write} (absent : k ∉ ws.map Write.key)
    (direction : Bool) (s : Sides) : replay direction k ws s = s := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [replay, ite_eq_right (Ne.symm absent.1), ih absent.2]

theorem once {ws : List Write} (unique : (ws.map Write.key).Nodup)
    {w : Write} (mem : w ∈ ws) (direction : Bool) (s : Sides) :
    replay direction w.key ws s = write direction w s := by
  induction ws with
  | nil => contradiction
  | cons first tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl|later
    · rw [replay, ite_eq_left rfl, untouched fresh]
    · have different : first.key ≠ w.key := by
        intro eq
        exact fresh (eq ▸ List.mem_map_of_mem (f := Write.key) later)
      rw [replay, ite_eq_right different, ih rest later]

def post (p : Pool) (amount : Nat) (s : Inventory) : Inventory :=
  fun k => replay p.cfg.baseInput k (posted p amount) (s k)

def Matches (c : SwapArithmetic.Config) (r : SwapArithmetic.Snapshot) (s : Sides) :=
  let i := s c.baseInput
  let o := s (!c.baseInput)
  BinLedger.Valid i ∧ BinLedger.Valid o ∧ i.total = o.total ∧
    i.reserve = reserveIn c r ∧ o.reserve = reserveOut c r

def Linked (p : Pool) (s : Inventory) :=
  ∀ k ∈ p.ids, Matches p.cfg (p.read k) (s k)

structure Credited (i o i' o' : BinLedger.Bin) (fee : Nat) : Prop where
  live : 0 < i.total
  supply : i'.total = i.total ∧ o'.total = o.total
  positions : i'.positions = i.positions ∧ o'.positions = o.positions
  inputPot : i'.pot = i.pot + fee
  growth : i'.growth = i.growth + fee * scale / i.total
  outputFixed : o'.pot = o.pot ∧ o'.growth = o.growth
  retained : remainder i fee < i.total
  exactGrowth : owed i'.growth i'.positions + remainder i fee = owed i.growth i.positions + fee * scale
  inputs : BinLedger.Valid i'
  outputs : BinLedger.Valid o'
  funded : owed i'.growth i'.positions ≤ i'.pot * scale

private theorem funded (i o : BinLedger.Bin) (net paid fee : Nat)
    (vi : BinLedger.Valid i) (vo : BinLedger.Valid o) (same : i.total = o.total)
    (positive : 0 < paid) (enough : paid ≤ o.reserve) :
    Credited i o (credit { i with reserve := i.reserve + net } fee)
      { o with reserve := o.reserve - paid } fee := by
  have live : 0 < i.total := by
    rw [same]
    apply Nat.pos_of_ne_zero
    intro h
    rw [vo.retired h] at enough
    omega
  have reserve := (BinLedger.edit vi (.input i net live)).1
  have feeStep := (BinLedger.edit reserve (.fee _ fee live)).1
  have outputStep := (BinLedger.edit vo (.output o paid enough)).1
  have floor := floor_exact i fee vi live
  rw [credit_eq]
  exact ⟨live, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, rfl, rfl, ⟨rfl,rfl⟩, floor.1, floor.2,
    feeStep, outputStep, solvent feeStep.covered⟩

def AtWrite (dir : Bool) (s s' : Inventory) (w : Write) : Prop :=
  Credited (s w.key dir) (s w.key (!dir)) (s' w.key dir) (s' w.key (!dir)) w.fee

variable {p : Pool} {s : Inventory} {amount minOut used paid : Nat} {full : Bool}

private theorem funded_fill {f : IndexedSwap.Fill} (linked : Linked p s)
    (update : Effects p amount f) :
    let w := fromFill p f
    let dir := p.cfg.baseInput
    let before := s f.key
    let after := write dir w before
    Credited (before dir) (before (!dir)) (after dir) (after (!dir)) w.fee := by
  obtain ⟨live,_,pos,_,_,_,eq,_⟩ := update
  obtain ⟨vi,vo,same,hi,ho⟩ := linked f.key live
  have enough : f.out * outputTick p.cfg ≤ (s f.key (!p.cfg.baseInput)).reserve := by
    rw [ho, ← eq]
    exact Nat.le_add_left _ _
  have result := funded _ _ (adjusted p.cfg (f.gross * inputTick p.cfg)) _
    (fromFill p f).fee vi vo same pos enough
  rw [hi, ho] at result
  cases dir : p.cfg.baseInput <;>
    simpa [fromFill, record, write, dir] using result

theorem credited (linked : Linked p s) (report : Report p amount minOut used paid full)
    (w : Write) (mem : w ∈ posted p amount) :
    AtWrite p.cfg.baseInput s (post p amount s) w := by
  unfold AtWrite post
  rw [once report.unique mem]
  rw [report.records] at mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  exact funded_fill linked (report.updates f hf)

/-- Replaying the combined reserve and pot writes keeps both per-asset
books valid and in agreement with the swap's post-state at every live key. -/
theorem preservation (linked : Linked p s) (report : Report p amount minOut used paid full) :
    ∀ k ∈ p.ids, Matches p.cfg (postBin p amount k) (post p amount s k) := by
  intro k hk
  by_cases present : k ∈ (posted p amount).map Write.key
  · obtain ⟨w,mem,rfl⟩ := List.mem_map.mp present
    have h := credited linked report w mem
    have same := (linked w.key hk).2.2.1
    refine ⟨h.inputs, h.outputs, h.supply.1.trans (same.trans h.supply.2.symm), ?_⟩
    unfold post postBin
    rw [once report.unique mem, applied report.unique mem]
    cases dir : p.cfg.baseInput <;> simp [reserveIn, reserveOut, write, dir, credit_eq]
  · rw [report.untouched k present, post, untouched present]
    exact linked k hk

def pot (dir : Bool) (s : Inventory) (ws : List Write) :=
  (ws.map fun w => (s w.key dir).pot).sum

def claims (dir : Bool) (s : Inventory) (ws : List Write) :=
  (ws.map fun w => owed (s w.key dir).growth (s w.key dir).positions).sum

def residual (dir : Bool) (s : Inventory) (ws : List Write) :=
  (ws.map fun w => remainder (s w.key dir) w.fee).sum

private theorem aggregate {dir : Bool} {s' : Inventory} {ws : List Write}
    (each : ∀ w ∈ ws, AtWrite dir s s' w) :
    pot dir s' ws = pot dir s ws + (ws.map Write.fee).sum ∧
    pot (!dir) s' ws = pot (!dir) s ws ∧
    claims dir s' ws + residual dir s ws = claims dir s ws + (ws.map Write.fee).sum * scale := by
  induction ws with
  | nil => simp [pot, claims, residual]
  | cons w ws ih =>
    have current := each w (List.mem_cons_self ..)
    obtain ⟨inp,out,accrued⟩ := ih (fun v hv => each v (List.mem_cons_of_mem _ hv))
    have eq := current.exactGrowth
    simp only [pot, claims, residual, List.map_cons, List.sum_cons, Nat.add_mul,
      current.inputPot, current.outputFixed.1] at inp out accrued ⊢
    refine ⟨by omega, by rw [out], ?_⟩
    rw [Nat.add_add_add_comm, eq, accrued, Nat.add_add_add_comm]

/-- The written bins are distinct. Their total fee-pot increase is exactly
the charge in SwapExecution. The exact increase in pre-checkpoint obligations
is that charge less the sum of the per-bin division remainders. -/
theorem distribution (linked : Linked p s) (report : Report p amount minOut used paid full) :
    let dir := p.cfg.baseInput
    let ws := posted p amount
    let s' := post p amount s
    (ws.map Write.key).Nodup ∧
    (∀ k, k ∉ ws.map Write.key → s' k = s k) ∧
    (∀ w ∈ ws, AtWrite dir s s' w) ∧
    pot dir s' ws = pot dir s ws + fees p amount ∧
    pot (!dir) s' ws = pot (!dir) s ws ∧
    claims dir s' ws + residual dir s ws = claims dir s ws + fees p amount * scale := by
  have each := credited linked report
  exact ⟨report.unique, fun k absent => untouched absent _ _, each, aggregate each⟩

/-- Reconcile the input vault with the *actual* reserve and pot changes.
No new or preexisting LP obligation is allowed to exceed its resulting pot. -/
theorem settlement {n : Nat} {before after : Ledger.State n} {auth : Ledger.Admit n}
    {src dst : Ledger.Asset} {trader vault recipient : Fin n}
    (linked : Linked p s) (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : execute p amount minOut full = some (used, paid))
    (different : src ≠ dst) (fromTrader : vault ≠ trader) (toRecipient : vault ≠ recipient)
    (committed : Ledger.run auth before
      (IndexedSwap.transfers src dst trader vault recipient used paid) = some after) :
    let dir := p.cfg.baseInput
    let ws := posted p amount
    let s' := post p amount s
    after.balance src vault + pot dir s ws =
      before.balance src vault + deposits p amount + pot dir s' ws ∧
    after.balance dst vault + withdrawals p amount = before.balance dst vault ∧
    pot (!dir) s' ws = pot (!dir) s ws ∧
    (∀ k ∈ p.ids, Matches p.cfg (postBin p amount k) (s' k)) ∧
    (∀ w ∈ ws, AtWrite dir s s' w) ∧
    claims dir s' ws + residual dir s ws = claims dir s ws + fees p amount * scale := by
  obtain ⟨report, _, income, outgoing, _⟩ :=
    SwapExecution.settlement valid ok different fromTrader toRecipient committed
  obtain ⟨_,_,each,inp,out,accrued⟩ := distribution linked report
  refine ⟨?_,outgoing,out,preservation linked report,each,accrued⟩
  rw [income, inp]
  omega

end SoraSwap.SwapFees

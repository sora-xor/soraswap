import SoraSwap.Accounting
import SoraSwap.BinIndex
import SoraSwap.Bins

/-!
DLMM quotes and execution use the same snapshot of the bins. Reflect the
keys for descending traversal. 'allowed' is the impact test against the
original price and 'limit' the configured positive visit limit. A gross
amount is measured in input ticks, an output in output ticks, and reserve
input and fee credits in units of 10⁻²⁸.
-/
namespace SoraSwap.IndexedSwap
open BinIndex Bins Pricing

abbrev Book := Int → Bin

/-- Select the portion of the ordered traversal processed by swap_plan.
A bin with no available output can be skipped. A partial use of available
output stops traversal, even when the input cap has bound first. -/
def visits (book : Book) (allowed : Int → Bool) : List Int → Nat → List Int
  | [], _ => []
  | x :: xs, input =>
    if allowed x then
      let (used, paid) := offer (book x) input
      let left := if 0 < used ∧ 0 < paid then input - used else input
      x :: (if left = 0 ∨ paid < (book x).available then [] else visits book allowed xs left)
    else []

structure Fill where
  key : Int
  gross : Nat
  out : Nat

def receipts (book : Book) : List Int → Nat → List Fill
  | [], _ => []
  | x :: xs, input =>
    let (used, paid) := offer (book x) input
    if 0 < used ∧ 0 < paid then
      ⟨x, used, paid⟩ :: receipts book xs (input - used)
    else receipts book xs input

def deposit (book : Book) (f : Fill) := net (book f.key).rate f.gross
def charge (book : Book) (f : Fill) := f.gross * (book f.key).rate.inputTick - deposit book f

def Safe (book : Book) (f : Fill) : Prop :=
  0 < f.gross ∧ 0 < f.out ∧ f.out ≤ (book f.key).available ∧
    f.out ≤ quote (book f.key).rate f.gross ∧
    ∀ cap, (book f.key).room = some cap → f.gross ≤ cap

variable {ids : List Int} {a : Int} {step : Int → Int} {book : Book}
  {allowed : Int → Bool} {limit input minOut tick used paid : Nat} {full : Bool}

theorem visit_order (book : Book) (allowed : Int → Bool) (keys : List Int) (input : Nat) :
    (visits book allowed keys input).Sublist keys ∧
    ∀ k ∈ visits book allowed keys input, allowed k = true := by
  induction keys generalizing input with
  | nil => simp [visits]
  | cons k ks ih =>
    by_cases ok : allowed k = true
    · simp only [visits, ok, ite_true]
      cases offer (book k) input with
      | mk amount output =>
        dsimp only
        generalize (if 0 < amount ∧ 0 < output then input - amount else input) = left
        split
        · exact ⟨.cons_cons k (List.nil_sublist _), by simpa using ok⟩
        · refine ⟨.cons_cons k (ih _).1, ?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | tail
          · exact ok
          · exact (ih _).2 _ tail
    · simp [visits, ok]

theorem receipt_bounds (book : Book) (keys : List Int) (input : Nat) :
    ((receipts book keys input).map Fill.key).Sublist keys ∧
    ∀ f ∈ receipts book keys input, Safe book f := by
  induction keys generalizing input with
  | nil => simp [receipts]
  | cons k ks ih =>
    have bound := constraints (book k) input
    cases eq : offer (book k) input with
    | mk q p =>
      rw [eq] at bound
      simp only [receipts, eq]
      split
      · rename_i positive
        refine ⟨.cons_cons k (ih _).1, ?_⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | tail
        · exact ⟨positive.1, positive.2, bound.2.2.1, bound.2.2.2, bound.2.1⟩
        · exact (ih _).2 _ tail
      · exact ⟨.cons k (ih _).1, (ih _).2⟩

/-- The aggregate amounts checked by the quote are exactly the sums of the
positive fills used by the execution loop, even for dust and empty bins. -/
theorem receipt_totals (book : Book) (keys : List Int) (input : Nat) :
    let fs := receipts book keys input
    let p := plan (keys.map book) input
    (fs.map Fill.gross).sum + p.remaining = input ∧
    (fs.map Fill.out).sum = p.output ∧
    (fs.map (deposit book)).sum = p.reserves ∧
    (fs.map (charge book)).sum = p.fees := by
  induction keys generalizing input with
  | nil => simp [receipts, plan]
  | cons k ks ih =>
    have bound := constraints (book k) input
    cases eq : offer (book k) input with
    | mk q p =>
      rw [eq] at bound
      simp only [List.map_cons, receipts, plan, eq]
      split
      · obtain ⟨total, output, reserve, fees⟩ := ih (input - q)
        have le : q ≤ input := bound.1
        simp only [List.map_cons, List.sum_cons, output, reserve, fees]
        refine ⟨by omega, ?_⟩
        simp [deposit, charge]
      · exact ih input

def schedule (book : Book) (allowed : Int → Bool) (limit input : Nat)
    (ids : List Int) (a : Int) (step : Int → Int) :=
  visits book allowed ((candidates ids a step).take limit) input

/-- A plan accepted for execution has only safe, ordered, distinct fills,
each in an impact-admissible live bin. The resulting cursor has valid
neighbors and every paid or debited tick is accounted for. -/
theorem execution {keys : List Int} {fs : List Fill}
    (h : Valid ids a step)
    (common : ∀ k ∈ ids, (book k).rate.inputTick = tick)
    (path : keys = schedule book allowed limit input ids a step)
    (executed : fs = receipts book keys input)
    (ok : settle (plan (keys.map book) input) input minOut full = some (used, paid)) :
    0 < used ∧ used ≤ input ∧ (full = true → used = input) ∧ 0 < paid ∧ minOut ≤ paid ∧
    fs.length ≤ limit ∧ fs.length ≤ 64 ∧ (fs.map Fill.key).Nodup ∧
    (fs.map Fill.key).Pairwise (· < ·) ∧
    (∀ f ∈ fs, f.key ∈ ids ∧ allowed f.key = true ∧ Safe book f) ∧
    (∃ k, (fs.map Fill.key).getLast? = some k ∧ Valid ids k step) ∧
    (fs.map Fill.gross).sum = used ∧ (fs.map Fill.out).sum = paid ∧
    (fs.map (deposit book)).sum + (fs.map (charge book)).sum = used * tick := by
  have within : keys.Sublist ((candidates ids a step).take limit) := by
    rw [path]
    exact (visit_order _ _ _ _).1
  have impact : ∀ k ∈ keys, allowed k = true := by
    rw [path]
    exact (visit_order _ _ _ _).2
  have subset := within.trans (List.take_sublist _ _)
  have live : ∀ k ∈ keys, k ∈ ids :=
    fun k hk => (((candidate_keys h).2 k).mp (subset.subset hk)).1
  have ticks : ∀ b ∈ keys.map book, b.rate.inputTick = tick := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    exact common k (live k hk)
  obtain ⟨pos, le, all, positive, minPaid, total⟩ := accepted ticks ok
  obtain ⟨parts, safe⟩ := receipt_bounds book keys input
  obtain ⟨debit, output, reserve, fees⟩ := receipt_totals book keys input
  rw [← executed] at parts safe debit output reserve fees
  have sub := parts.trans subset
  have cap := Nat.le_trans sub.length_le (candidate_capacity h)
  have count := Nat.le_trans (parts.trans within).length_le (List.length_take_le _ _)
  rw [List.length_map] at cap count
  have known (k : Int) (m : k ∈ fs.map Fill.key) := live k (parts.subset m)
  simp [settle] at ok
  obtain ⟨_, eqUsed, eqPaid⟩ := ok
  refine ⟨pos, le, all, positive, minPaid, count, cap, no_revisits h sub,
    (candidate_keys h).1.sublist sub, ?_, ?_, by omega, output.trans eqPaid, ?_⟩
  · intro f hf
    have m := parts.subset (List.mem_map_of_mem (f := Fill.key) hf)
    exact ⟨live _ m, impact _ m, safe f hf⟩
  · cases lastKey : (fs.map Fill.key).getLast? with
    | none =>
      have empty : fs = [] := by simpa using lastKey
      simp [empty] at output
      omega
    | some k =>
      obtain ⟨ys, tail⟩ := List.getLast?_eq_some_iff.mp lastKey
      exact ⟨k, rfl, move_cursor h (known _ (by rw [tail]; simp))⟩
  · rw [reserve, fees, total]

open Ledger Accounting

/-- Two transfers in swap_direction, allowing a recipient distinct from
the trader. State units are common to the vault, supply and per-bin sums. -/
def transfers {n : Nat} (src dst : Asset) (trader vault recipient : Fin n)
    (inputUnits outputUnits : Nat) : List (Op n) :=
  [⟨src, .transfer trader vault inputUnits⟩, ⟨dst, .transfer vault recipient outputUnits⟩]

theorem custody {n : Nat} {s t : State n} {auth : Admit n}
    {src dst : Asset} {trader vault recipient : Fin n} {outputTick : Nat}
    {fs : List Fill} (different : src ≠ dst)
    (fromTrader : vault ≠ trader) (toRecipient : vault ≠ recipient)
    (out : (fs.map Fill.out).sum = paid)
    (creditIn : (fs.map (deposit book)).sum + (fs.map (charge book)).sum = used * tick)
    (committed : run auth s (transfers src dst trader vault recipient
      (used * tick) (paid * outputTick)) = some t) :
    t.balance src vault = s.balance src vault +
      ((fs.map (deposit book)).sum + (fs.map (charge book)).sum) ∧
    t.balance dst vault + (fs.map Fill.out).sum * outputTick = s.balance dst vault ∧
    t.balance src trader + used * tick = s.balance src trader ∧
    t.balance dst recipient = s.balance dst recipient + paid * outputTick ∧
    (∀ asset, t.supply asset = s.supply asset) ∧
    ∀ asset, asset ≠ src → asset ≠ dst → t.balance asset = s.balance asset := by
  rw [out, creditIn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sumFor, transfers, credit, debit, different.symm, fromTrader] using
      (exact_batch src vault committed).1
  · simpa [sumFor, transfers, credit, debit, different, toRecipient] using
      (exact_batch dst vault committed).1
  · simpa [sumFor, transfers, credit, debit, different.symm, fromTrader.symm] using
      (exact_batch src trader committed).1
  · simpa [sumFor, transfers, credit, debit, different, toRecipient.symm] using
      (exact_batch dst recipient committed).1
  · intro asset
    simpa [sumFor, transfers, issued, destroyed] using (exact_batch asset vault committed).2
  · intro asset noSrc noDst
    funext account
    simpa [sumFor, transfers, noSrc.symm, noDst.symm] using (exact_batch asset account committed).1

end SoraSwap.IndexedSwap

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeSnapshot
import NativeBridgeWindow

/-!
Replay the paid mandates on a detached ledger view. The retirement
book itself receives no extra transfer. For every other recorded tick,
require equality of the mapped asset specs, supplies and wallet amounts
at its two boundaries. Changes outside this projection are unrestricted.
The proof assumes authentic, complete observations and an opening match.
-/
namespace SoraSwap.NativeBridgeRefresh
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation)
open NativeBridgeLink (Registry)
open NativeBridgeReserve (Receipt)
open NativeBridgeSteps (Snapshot Tick Trace Authentic finish select review)
open NativeBridgeWindow (spent received)
open NativeBridgeSnapshot (refresh indices counted Covered)
open NativeBridgeCredits (key credit debit)
open BridgeClaims (units)
open BridgeRetirement (Book)
open NativeScale (Matches)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w u v : Snapshot P} {s t : Book n} {m : Mandate n} {o : Observation P n}
  {ms : List (Mandate n)} {xs : List (Tick P n)} {l : SoraSwap.Ledger.State n}

structure Frame (b : Registry n) (w u : Snapshot P) : Prop where
  spec : ∀ a, u.ledger.spec (b.layout.id a) = w.ledger.spec (b.layout.id a)
  supply : ∀ a, u.ledger.supply (b.layout.id a) = w.ledger.supply (b.layout.id a)
  wallets : ∀ a i, u.ledger.amount (b.layout.key a i) = w.ledger.amount (b.layout.key a i)

def Quiet (b : Registry n) : Snapshot P → List (Tick P n) → Prop
  | _, [] => True
  | w, .other u :: xs => Frame b w u ∧ Quiet b u xs
  | _, .paid _ u :: xs => Quiet b u xs

def replay (b : Registry n) (e : Env P) :
    SoraSwap.Ledger.State n → List (Mandate n) → SoraSwap.Ledger.State n
  | l, [] => l
  | l, m :: ms => replay b e (refresh b e m l) ms

def deficit (b : Registry n) (e : Env P) (ms : List (Mandate n)) :=
  (ms.map fun (m : Mandate n) => units m.permit.payout - counted b e m).sum

def check (b : Registry n) (e : Env P) (ms : List (Mandate n)) :=
  ms.all fun m => decide (counted b e m = units m.permit.payout)

theorem Frame.transfer (h : Frame b w u) (before : Matches b.layout l w.ledger) :
    Matches b.layout l u.ledger :=
  ⟨fun a => (h.spec a).trans (before.spec a),
   fun a => (h.supply a).trans (before.supply a),
   fun a i => (h.wallets a i).trans (before.balances a i)⟩

theorem Quiet.take (h : Quiet b w xs) (i : Nat) : Quiet b w (xs.take i) := by
  induction xs generalizing w i with
  | nil => simp [Quiet]
  | cons tick xs ih =>
    cases i with
    | zero => exact True.intro
    | succ i =>
      cases tick with
      | other u => exact ⟨h.1,ih h.2 i⟩
      | paid x u => exact ih h i

theorem bounded (b : Registry n) (e : Env P) (m : Mandate n) :
    counted b e m ≤ units m.permit.payout := by
  rw [NativeBridgeSnapshot.credits,← BridgeClaims.split]
  cases m.sink with
  | none => dsimp only; split <;> omega
  | some _ => dsimp only; split <;> split <;> omega

theorem check_iff : check b e ms = true ↔ ∀ m ∈ ms, Covered b e m := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,NativeBridgeSnapshot.coverage]

theorem zero_iff : deficit b e ms = 0 ↔ check b e ms = true := by
  induction ms with
  | nil => simp [deficit,check]
  | cons m ms ih =>
    have le := bounded b e m
    change units m.permit.payout - counted b e m + deficit b e ms = 0 ↔
      (decide (counted b e m = units m.permit.payout) && check b e ms) = true
    have full : units m.permit.payout - counted b e m = 0 ↔
        counted b e m = units m.permit.payout := by omega
    rw [Nat.add_eq_zero_iff,ih,Bool.and_eq_true,decide_eq_true_eq,full]

theorem matched (h : Receipt b e v s t m o)
    (before : Matches b.layout l o.prior.ledger) :
    Matches b.layout (refresh b e m l) o.later.ledger := by
  constructor
  · intro a
    rw [NativeBridgeCredits.spec h.native h.exactPlans]
    exact before.spec a
  · intro a
    rw [h.native.supply]
    exact before.supply a
  · intro a i
    simp only [refresh,← before.balances,← h.wallet,Nat.add_sub_cancel]

theorem unchanged (h : Receipt b e v s t m o) {a : SoraSwap.Ledger.Asset} (other : a ≠ b.xor) :
    (refresh b e m l).balance a = l.balance a := by
  funext i
  have apart (x : AccountId) : b.layout.key a i ≠ key e m.network x := by
    intro eq
    apply other
    apply b.layout.distinct
    rw [← b.layout.definition a i,eq]
    exact NativeBridgeLink.pays h.assigned
  have sink : m.sink.map (key e m.network) ≠ some (b.layout.key a i) := by
    intro paid
    obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp paid
    exact apart x eq.symm
  simp only [refresh,NativeBridgeCredits.credit,NativeBridgeCredits.debit,
    apart,sink,if_false,Nat.add_zero,Nat.sub_zero]

private theorem sum_add (xs : List (Fin n)) (f g : Fin n → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem loss (h : Receipt b e v s t m o) (before : Matches b.layout l o.prior.ledger) :
    ((List.finRange n).map ((refresh b e m l).balance b.xor)).sum +
      (units m.permit.payout - counted b e m) = ((List.finRange n).map (l.balance b.xor)).sum := by
  have each (i : Fin n) :
      (refresh b e m l).balance b.xor i + debit e m (b.layout.key b.xor i) =
      l.balance b.xor i + credit e m (b.layout.key b.xor i) := by
    rw [← (matched h before).balances,← before.balances]
    exact h.wallet _
  have eq := congrArg (fun f => ((List.finRange n).map f).sum) (funext each)
  dsimp only at eq
  rw [sum_add,sum_add] at eq
  have total :
      ((List.finRange n).map ((refresh b e m l).balance b.xor)).sum + units m.permit.payout =
      ((List.finRange n).map (l.balance b.xor)).sum + counted b e m := by
    rw [← NativeBridgeSnapshot.gross h]
    simpa only [counted,indices,List.map_map,Function.comp_def] using eq
  have le := bounded b e m
  omega

structure Report (b : Registry n) (e : Env P) (l : SoraSwap.Ledger.State n)
    (ms : List (Mandate n)) (u : Snapshot P) : Prop where
  matched : Matches b.layout (replay b e l ms) u.ledger
  policy : (replay b e l ms).policy = l.policy
  supply : (replay b e l ms).supply = l.supply
  wallets : ∀ a i, let k := b.layout.key a i
    (replay b e l ms).balance a i + spent e ms k = l.balance a i + received e ms k
  unchanged : ∀ a, a ≠ b.xor → (replay b e l ms).balance a = l.balance a
  conservation : ((List.finRange n).map ((replay b e l ms).balance b.xor)).sum + deficit b e ms =
    ((List.finRange n).map (l.balance b.xor)).sum

theorem report (h : Trace b e v s w ms xs t) (quiet : Quiet b w xs)
    (before : Matches b.layout l w.ledger) : Report b e l ms (finish w xs) := by
  induction h generalizing l with
  | nil => exact ⟨before,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  | other _ _ ih => exact ih quiet.2 (quiet.1.transfer before)
  | @paid s t z w u m ms x xs one _ ih =>
    have next := matched one before
    have rest := ih quiet next
    refine ⟨rest.matched,rest.policy,rest.supply,?_,?_,?_⟩
    · intro a i
      have tail := rest.wallets a i
      have oneStep : (refresh b e m l).balance a i + debit e m (b.layout.key a i) =
          l.balance a i + credit e m (b.layout.key a i) := by
        rw [← next.balances,← before.balances]
        exact one.wallet _
      simp only [replay,spent,received,List.map_cons,List.sum_cons] at tail ⊢
      omega
    · intro a other
      exact (rest.unchanged a other).trans (unchanged one other)
    · have tail := rest.conservation
      have head := loss one before
      simp only [replay,deficit,List.map_cons,List.sum_cons] at tail ⊢
      omega

theorem Report.backed_iff (r : Report b e l ms u) (safe : SoraSwap.Ledger.Backed l) :
    SoraSwap.Ledger.Backed (replay b e l ms) ↔ check b e ms = true := by
  rw [← zero_iff]
  have eq := r.conservation
  rw [safe] at eq
  constructor
  · intro after
    rw [after,r.supply] at eq
    omega
  · intro full a
    rw [r.supply]
    by_cases coin : a = b.xor
    · rw [coin]
      rwa [full,Nat.add_zero] at eq
    · rw [r.unchanged a coin,safe]

theorem Report.covered_iff (r : Report b e l ms u) (safe : SoraSwap.Ledger.Backed l) :
    SoraSwap.Ledger.Backed (replay b e l ms) ↔ ∀ m ∈ ms, Covered b e m :=
  (r.backed_iff safe).trans check_iff

theorem verified (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true))
    (quiet : Quiet b w xs) (before : Matches b.layout l w.ledger) :
    Report b e l ms (finish w xs) :=
  report (NativeBridgeSteps.verified auth ok).1 quiet before

theorem prefixes (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true))
    (quiet : Quiet b w xs) (before : Matches b.layout l w.ledger) (i : Nat) :
    let first := xs.take i
    Report b e l (ms.take (select w first).length) (finish w first) := by
  obtain ⟨pre,post,mid,eq,len,left,_⟩ := NativeBridgeWindow.cut (NativeBridgeSteps.verified auth ok).1 i
  dsimp only
  rw [eq,← len,List.take_left]
  exact report left (quiet.take i) before

/-- A missing positive credit cannot be offset by a later payment. -/
theorem deficit_le (b : Registry n) (e : Env P) (ms : List (Mandate n)) (j : Nat) :
    deficit b e (ms.take j) ≤ deficit b e ms := by
  have split := congrArg (deficit b e) (List.take_append_drop j ms)
  rw [deficit,List.map_append,List.sum_append] at split
  exact Nat.le.intro split

theorem allBacked (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true))
    (quiet : Quiet b w xs) (before : Matches b.layout l w.ledger) (safe : SoraSwap.Ledger.Backed l)
    (full : check b e ms = true) (i : Nat) :
    SoraSwap.Ledger.Backed (replay b e l (ms.take (select w (xs.take i)).length)) := by
  apply ((prefixes auth ok quiet before i).backed_iff safe).mpr
  apply zero_iff.mp
  apply Nat.eq_zero_of_le_zero
  exact Nat.le_trans (deficit_le b e ms _) (Nat.le_of_eq (zero_iff.mpr full))

/-- Since replay advances only at paid ticks, matching at every boundary
    requires exactly the stated frame on the other ticks. -/
theorem quiet_iff (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true))
    (before : Matches b.layout l w.ledger) :
    Quiet b w xs ↔ ∀ i, let first := xs.take i
      Matches b.layout (replay b e l (ms.take (select w first).length)) (finish w first).ledger := by
  constructor
  · intro quiet i
    exact (prefixes auth ok quiet before i).matched
  intro agreement
  have trace := (NativeBridgeSteps.verified auth ok).1
  generalize finish w xs = final at trace
  clear auth ok
  induction trace generalizing l with
  | nil => exact True.intro
  | @other s t w u ms xs _ _ ih =>
    have next : Matches b.layout l u.ledger := agreement 1
    refine ⟨⟨?_,?_,?_⟩,ih next (fun i => agreement (i+1))⟩
    · exact fun a => (next.spec a).trans (before.spec a).symm
    · exact fun a => (next.supply a).trans (before.supply a).symm
    · exact fun a i => (next.balances a i).trans (before.balances a i).symm
  | @paid s t z w u m ms x xs _ _ ih =>
    exact ih (l := refresh b e m l) (agreement 1) (fun i => agreement (i+1))

end SoraSwap.NativeBridgeRefresh

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeRefresh.Frame.transfer,
      `SoraSwap.NativeBridgeRefresh.Quiet.take,
      `SoraSwap.NativeBridgeRefresh.bounded,
      `SoraSwap.NativeBridgeRefresh.check_iff,
      `SoraSwap.NativeBridgeRefresh.zero_iff,
      `SoraSwap.NativeBridgeRefresh.matched,
      `SoraSwap.NativeBridgeRefresh.unchanged,
      `SoraSwap.NativeBridgeRefresh.loss,
      `SoraSwap.NativeBridgeRefresh.report,
      `SoraSwap.NativeBridgeRefresh.Report.backed_iff,
      `SoraSwap.NativeBridgeRefresh.Report.covered_iff,
      `SoraSwap.NativeBridgeRefresh.verified,
      `SoraSwap.NativeBridgeRefresh.prefixes,
      `SoraSwap.NativeBridgeRefresh.deficit_le,
      `SoraSwap.NativeBridgeRefresh.allBacked,
      `SoraSwap.NativeBridgeRefresh.quiet_iff] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEffects
import NativeLedger
import NativeWallet

/-!
Reconcile a successful handler trace, including every write around its
principal events. In particular, a relocation moves the *current* balance,
so we must replay even the events excluded from an auxiliary subtotal.
-/
namespace SoraSwap.NativePosting

open Iroha (LedgerEvent AssetKey AssetDefId replay burnedBy mintedBy)
open NativeEffects (Segment trace principal)
open Native (Batch debit credit total)
open NativeWallet (paid received volume)

abbrev Tagged := Bool × LedgerEvent

def mark (rows : List Segment) : List Tagged :=
  rows.flatMap fun r =>
    r.prior.map (false, ·) ++ (true, r.operation) :: r.later.map (false, ·)

def full (xs : List Tagged) := xs.map Prod.snd
def selected (xs : List Tagged) := (xs.filter Prod.fst).map Prod.snd
def extras (xs : List Tagged) := (xs.filter fun x => !x.1).map Prod.snd

theorem full_mark (rows : List Segment) : full (mark rows) = trace rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp [mark, full, trace, Segment.trace, Function.comp_def] at ih ⊢
    exact ih

theorem selected_mark (rows : List Segment) : selected (mark rows) = principal rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have skip (es : List LedgerEvent) : es.filter (fun _ => false) = [] := by
      induction es <;> simp_all
    simp [mark, selected, principal, skip, List.filter_map, Function.comp_def] at ih ⊢
    exact ih

abbrev Flow := Iroha.Ledger → AssetKey → LedgerEvent → Nat

def auxiliary (f : Flow) (k : AssetKey) : Iroha.Ledger → List Tagged → Nat
  | _, [] => 0
  | l, (b,e) :: xs =>
    match e.apply l with
    | .error _ => 0
    | .ok u => (if b then 0 else f l k e) + auxiliary f k u xs

variable {l u v : Iroha.Ledger} {xs pre post : List Tagged} {k : AssetKey}
  {b : Bool} {e : LedgerEvent} {rows : List Segment}

theorem full_append (pre post : List Tagged) :
    full (pre ++ post) = full pre ++ full post := List.map_append

theorem selected_append (pre post : List Tagged) :
    selected (pre ++ post) = selected pre ++ selected post := by
  simp [selected]

theorem auxiliary_append (f : Flow) (k : AssetKey)
    (before : replay (full pre) l = .ok u) (post : List Tagged) :
    auxiliary f k l (pre ++ post) = auxiliary f k l pre + auxiliary f k u post := by
  induction pre generalizing l with
  | nil => cases before; simp [auxiliary]
  | cons x ys ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨m, step, rest⟩ := Iroha.replay_cons_ok before
    simp only [List.cons_append, auxiliary, step, ih rest, Nat.add_assoc]

theorem separate (f : Flow) (g : LedgerEvent → Nat)
    (static : ∀ t x, NativeWallet.principal x → f t k x = g x)
    (ok : replay (full xs) l = .ok v) (kind : ∀ x ∈ selected xs, NativeWallet.principal x) :
    total f k l (full xs) = volume g (selected xs) + auxiliary f k l xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨m, step, rest⟩ := Iroha.replay_cons_ok ok
    cases b
    · have sel : selected ((false, e) :: xs) = selected xs := rfl
      rw [sel] at kind
      rw [sel, show full ((false,e) :: xs) = e :: full xs from rfl]
      simp only [total, step, auxiliary, Bool.false_eq_true, ↓reduceIte, ih rest kind]
      omega
    · have sel : selected ((true, e) :: xs) = e :: selected xs := rfl
      rw [sel] at kind
      have tail := ih rest (fun x mem => kind x (.tail _ mem))
      rw [sel, show full ((true,e) :: xs) = e :: full xs from rfl]
      simp only [total, step, auxiliary, ↓reduceIte, tail, static l e (kind e (.head _)),
        volume, List.map_cons, List.sum_cons, Nat.zero_add, Nat.add_assoc]

theorem split_volume (g : LedgerEvent → Nat) (xs : List Tagged) :
    volume g (full xs) = volume g (selected xs) + volume g (extras xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    cases b <;>
      simp [full, selected, extras, volume] at ih ⊢ <;> omega

theorem charge (l : Iroha.Ledger) (k : AssetKey) (e : LedgerEvent)
    (kind : NativeWallet.principal e) : debit l k e = paid k e := by
  cases e <;> first | rfl | contradiction

theorem receipt (l : Iroha.Ledger) (k : AssetKey) (e : LedgerEvent)
    (kind : NativeWallet.principal e) : credit l k e = received k e := by
  cases e <;> first | rfl | contradiction

/-- These are gross totals. A later credit cannot reduce a prior debit. -/
structure Reconciled (l : Iroha.Ledger) (xs : List Tagged) (v : Iroha.Ledger) : Prop where
  replayed : replay (full xs) l = .ok v
  keeps : ∀ d, ∀ e ∈ full xs, e.retires d = false
  kind : ∀ x ∈ selected xs, NativeWallet.principal x
  debits : ∀ k, total debit k l (full xs) =
    volume (paid k) (selected xs) + auxiliary debit k l xs
  credits : ∀ k, total credit k l (full xs) =
    volume (received k) (selected xs) + auxiliary credit k l xs
  balances : ∀ k, v.amount k + volume (paid k) (selected xs) + auxiliary debit k l xs =
    l.amount k + volume (received k) (selected xs) + auxiliary credit k l xs
  supply : ∀ d, v.supply d + burnedBy d (selected xs) + burnedBy d (extras xs) =
    l.supply d + mintedBy d (selected xs) + mintedBy d (extras xs)

theorem account (ok : replay (full xs) l = .ok v)
    (keeps : ∀ d, ∀ e ∈ full xs, e.retires d = false)
    (kind : ∀ x ∈ selected xs, NativeWallet.principal x) : Reconciled l xs v := by
  have debits (k : AssetKey) := separate (k := k) debit (paid k) (fun t => charge t k) ok kind
  have credits (k : AssetKey) := separate (k := k) credit (received k) (fun t => receipt t k) ok kind
  refine ⟨ok, keeps, kind, debits, credits, ?_, ?_⟩
  · intro k
    simpa only [debits, credits, Nat.add_assoc] using Native.exact_trace k ok (keeps _)
  · intro d
    have out : burnedBy d (full xs) = burnedBy d (selected xs) + burnedBy d (extras xs) :=
      split_volume (·.burned d) xs
    have add : mintedBy d (full xs) = mintedBy d (selected xs) + mintedBy d (extras xs) :=
      split_volume (·.minted d) xs
    simpa only [out, add, Nat.add_assoc] using Iroha.replay_supply ok d (keeps d)

theorem reconcile (run : Batch l (full xs) v)
    (kind : ∀ x ∈ selected xs, NativeWallet.principal x) : Reconciled l xs v := by
  exact account run.replayed.1 run.replayed.2 kind

/-- Split within any handler, including before or after its main write. -/
theorem cut (all : Reconciled l xs v) (atCut : xs = pre ++ post) :
    ∃ mid, Reconciled l pre mid ∧ Reconciled mid post v ∧
      ∀ f k, auxiliary f k l xs = auxiliary f k l pre + auxiliary f k mid post := by
  subst xs
  have ok := all.replayed
  have keep := all.keeps
  have kind := all.kind
  rw [full_append, Iroha.replay_append] at ok
  rw [full_append] at keep
  rw [selected_append] at kind
  cases before : replay (full pre) l with
  | error err => rw [before] at ok; contradiction
  | ok mid =>
    rw [before] at ok
    refine ⟨mid, account before ?_ ?_, account ok ?_ ?_, fun f k => auxiliary_append f k before post⟩
    · exact fun d x mem => keep d x (List.mem_append_left _ mem)
    · exact fun x mem => kind x (List.mem_append_left _ mem)
    · exact fun d x mem => keep d x (List.mem_append_right _ mem)
    · exact fun x mem => kind x (List.mem_append_right _ mem)

/-- Identify the exact pre-event balance and include this debit in the
    cumulative bound even when the same instruction credits this key. -/
theorem position (all : Reconciled l xs v) (atEvent : xs = pre ++ (b,e) :: post) :
    ∃ before after, Reconciled l pre before ∧ e.apply before = .ok after ∧
      Reconciled after post v ∧ ∀ k,
      (after.amount k + debit before k e = before.amount k + credit before k e) ∧
      debit before k e ≤ before.amount k ∧
      volume (paid k) (selected pre) + auxiliary debit k l pre + debit before k e ≤
        l.amount k + volume (received k) (selected pre) + auxiliary credit k l pre ∧
      (b = false → auxiliary debit k l xs =
        auxiliary debit k l pre + debit before k e + auxiliary debit k after post) := by
  obtain ⟨before, first, rest, sum⟩ := cut all atEvent
  obtain ⟨after, step, last⟩ := Iroha.replay_cons_ok rest.replayed
  have tail : Reconciled after post v := account last
    (fun d x mem => rest.keeps d x (.tail _ mem)) (by
      intro x mem
      apply rest.kind
      cases b
      · exact mem
      · exact .tail e mem)
  refine ⟨before, after, first, step, tail, ?_⟩
  intro k
  obtain ⟨enough, exactAmt⟩ :=
    Native.exact_event (e := e) k step (rest.keeps k.definition e (.head _))
  have balance := first.balances k
  refine ⟨exactAmt, enough, by omega, ?_⟩
  rintro rfl
  rw [sum]
  simp only [auxiliary, step, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]

def cost (l : Iroha.Ledger) (k : AssetKey) (e : LedgerEvent) :=
  debit l k e - credit l k e

theorem auxiliary_cost (l : Iroha.Ledger) (k : AssetKey) (xs : List Tagged) :
    auxiliary cost k l xs ≤ auxiliary debit k l xs := by
  induction xs generalizing l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    cases step : e.apply l with
    | error err => simp [auxiliary, step]
    | ok mid =>
      have tail := ih mid
      cases b <;> simp [auxiliary, step, cost] <;> omega

/-- An allowance on signed outgoing amounts and a separate gross limit
    on the other writes together bound actual outgoing amounts, even at
    cuts strictly inside an admission or a settlement. -/
theorem prefix_cap (all : Reconciled l xs v) (atCut : xs = pre ++ post)
    {cap side : Nat}
    (signed : volume (fun e => paid k e - received k e) (selected pre) ≤ cap)
    (other : auxiliary debit k l xs ≤ side) :
    total cost k l (full pre) ≤ cap + side := by
  obtain ⟨mid, first, _, sum⟩ := cut all atCut
  rw [separate cost (fun e => paid k e - received k e) (by
    intro t x kind
    rw [cost, charge t k x kind, receipt t k x kind]) first.replayed first.kind]
  rw [sum] at other
  exact Nat.add_le_add signed (Nat.le_trans (auxiliary_cost l k pre) (by omega))

end SoraSwap.NativePosting

open Lean in
run_elab do
  for name in #[`SoraSwap.NativePosting.full_mark, `SoraSwap.NativePosting.selected_mark,
      `SoraSwap.NativePosting.reconcile, `SoraSwap.NativePosting.cut,
      `SoraSwap.NativePosting.position, `SoraSwap.NativePosting.prefix_cap] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked gross ledger effects and funding at every native event position"

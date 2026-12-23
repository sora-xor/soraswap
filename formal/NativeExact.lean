/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSignedCheck
import NativeAuxiliary

/-!
When no auxiliary charges are allowed, the complete handler replay must
realize all journal amounts, supplies and specifications. Account presence
and the storage of zero-valued entries are deliberately separate from
these quantity claims.
-/
namespace SoraSwap.NativeExact

open Iroha (AssetDefId AssetKey LedgerEvent NumericSpec burnedBy replay)
open NativeEffects (Segment trace)
open NativePosting (Tagged mark full selected extras auxiliary)
open NativeScale (Layout Matches)
open Native (debit credit total)
open MultiSigner (Directory Step invocations)
open NativeRealization (Report expected)
open AssetAccess (Entry)
open SignerTimeline (Population)
open NativeOwnerRules (Encoding)

variable {l u v base f : Iroha.Ledger} {xs : List Tagged} {e : LedgerEvent}

def update (d : AssetDefId) (spec : Option NumericSpec) : LedgerEvent → Option NumericSpec
  | .define other s => if d = other then some s else spec
  | .retire other => if d = other then none else spec
  | _ => spec

theorem next_spec (ok : e.apply l = .ok v) (d : AssetDefId) :
    v.spec d = update d (l.spec d) e := by
  cases e with
  | move =>
    obtain ⟨_,_,_,_,_,_,same,_,_⟩ := Iroha.Ledger.move_ok ok
    exact congrFun same d
  | mint =>
    obtain ⟨_,_,same,_⟩ := Iroha.Ledger.mint_ok ok
    exact congrFun same d
  | burn =>
    obtain ⟨_,_,_,_,same,_,_,_⟩ := Iroha.Ledger.burn_ok ok
    exact congrFun same d
  | relocate =>
    obtain ⟨_,_,_,_,same,_,_⟩ := Iroha.Ledger.relocate_ok ok
    exact congrFun same d
  | account => cases ok; rfl
  | define | retire =>
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    · cases ok; rfl

open NativeAuxiliary (Allowed)

theorem specs (physical : replay (full xs) l = .ok v) (principal : replay (selected xs) base = .ok f)
    (same : l.spec = base.spec) (only : ∀ x ∈ extras xs, Allowed x) :
    v.spec = f.spec := by
  induction xs generalizing l base with
  | nil => cases physical; cases principal; exact same
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨u,step,rest⟩ := Iroha.replay_cons_ok (e := e) physical
    cases b
    · refine ih rest principal ?_ (fun y mem => only y (.tail _ mem))
      funext d
      rw [next_spec step, same]
      have kind := only e (.head _)
      cases e <;> first | rfl | contradiction
    · obtain ⟨a,here,tail⟩ := Iroha.replay_cons_ok (e := e) principal
      refine ih rest tail ?_ only
      funext d
      rw [next_spec step, next_spec here, same]

theorem zero_event (kind : Allowed e) (none : ∀ k, debit l k e = 0) :
    (∀ k, credit l k e = 0) ∧ ∀ d, e.burned d = 0 := by
  cases e with
  | move s t q =>
    have zero : q = 0 := by simpa [debit] using none s
    simp [credit, LedgerEvent.burned, zero]
  | burn s q =>
    have zero : q = 0 := by simpa [debit] using none s
    simp [credit, LedgerEvent.burned, zero]
  | account => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | _ => contradiction

theorem zero (ok : replay (full xs) l = .ok v)
    (only : ∀ x ∈ extras xs, Allowed x) (none : ∀ k, auxiliary debit k l xs = 0) :
    (∀ k, auxiliary credit k l xs = 0) ∧ ∀ d, burnedBy d (extras xs) = 0 := by
  induction xs generalizing l with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨u,step,rest⟩ := Iroha.replay_cons_ok (e := e) ok
    cases b
    · simp only [auxiliary, step, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff] at none
      obtain ⟨gain,loss⟩ := zero_event (l := l) (only e (.head _)) (fun k => (none k).1)
      obtain ⟨credits,burns⟩ := ih rest (fun y mem => only y (.tail _ mem)) (fun k => (none k).2)
      constructor
      · intro k
        simp [auxiliary,step,gain,credits]
      · intro d
        change burnedBy d (e :: extras xs) = 0
        simp only [burnedBy, List.map_cons, List.sum_cons, loss, Nat.zero_add]
        exact burns d
    · simp only [auxiliary,step,↓reduceIte,Nat.zero_add] at none
      obtain ⟨credits,burns⟩ := ih rest only none
      exact ⟨fun k => by simp [auxiliary,step,credits],burns⟩

variable {n : Nat} {p : Population} {users : Directory} {entries : List Entry}
  {s : Ledger.State n} {steps : List (Step p n)} {allow : EffectAudit.Permits n}
  {chain : UInt16} {enc : Encoding} {protect : Iroha.AccountId → Bool}
  {m : Layout n} {rows : List Segment} {limit : AssetKey → Nat}

structure Exact (m : Layout n) (s : Ledger.State n) (steps : List (Step p n))
    (l f : Iroha.Ledger) (rows : List Segment) (v : Iroha.Ledger) : Prop where
  closing : Matches m (MultiSigner.ledger s steps) v
  amounts : ∀ k, v.amount k = f.amount k
  supplies : v.supply = f.supply
  specs : v.spec = f.spec
  charges : ∀ k, total debit k l (trace rows) =
    NativeWallet.volume (NativeWallet.paid k) (expected m s steps)
  credits : ∀ k, total credit k l (trace rows) =
    NativeWallet.volume (NativeWallet.received k) (expected m s steps)

theorem exact_amounts
    (r : Report entries users s steps allow chain enc protect m l base f rows v limit)
    (none : ∀ k, auxiliary debit k l (mark rows) = 0) : Exact m s steps l f rows v := by
  have only := NativeAuxiliary.fenced r.native
  have mint := NativeAuxiliary.no_mint r.native
  have receipt := r.signed.permits.receipt
  have order : expected m s steps = selected (mark rows) :=
    r.ordered.trans (NativePosting.selected_mark rows).symm
  have replayed : replay (selected (mark rows)) base = .ok f := by
    rw [← order]
    exact receipt.replay
  have stable := specs r.actual.replayed replayed
    (show l.spec = base.spec from (congrArg Iroha.Ledger.spec r.opening).symm) only
  obtain ⟨gain,burn⟩ := zero r.actual.replayed only none
  have amounts (k : AssetKey) : v.amount k = f.amount k := by
    simpa only [gain,none,Nat.add_zero] using r.balances k
  have supplies : v.supply = f.supply := by
    funext d
    simpa only [mint,burn,Nat.add_zero] using r.supply d
  refine ⟨⟨?_,?_,?_⟩, amounts, supplies, stable, ?_, ?_⟩
  · intro a
    rw [stable]
    exact receipt.result.spec a
  · intro a
    rw [supplies]
    exact receipt.result.supply a
  · intro a i
    rw [amounts]
    exact receipt.result.balances a i
  · intro k
    simpa only [NativePosting.full_mark,order,none,Nat.add_zero] using r.actual.debits k
  · intro k
    simpa only [NativePosting.full_mark,order,gain,Nat.add_zero] using r.actual.credits k

open NativeSignedCheck (audit)
open NativeHandlerSegments (Segmented)
open SignerAudit (inputs)

/-- Comparing gross debits is sufficient to recover the strict decision
    from a less restrictive one. Equal net amounts alone would miss a
    fee that was later refunded. -/
theorem strict_iff
    (r : Report entries users s steps allow chain enc protect m l base f rows v limit)
    (pass : audit p users s (inputs steps) allow chain enc protect m l rows limit = true) :
    audit p users s (inputs steps) allow chain enc protect m l rows (fun _ => 0) = true ↔
      ∀ k, total debit k l (trace rows) = NativeWallet.volume (NativeWallet.paid k) (expected m s steps) := by
  have order := r.ordered.trans (NativePosting.selected_mark rows).symm
  have gross (k : AssetKey) := r.actual.debits k
  simp only [NativePosting.full_mark, ← order] at gross
  rw [NativeSignedCheck.audit_iff,NativeEffectCheck.check_iff]
  constructor
  · rintro ⟨_,_,_,bound⟩ k
    rw [gross,Nat.eq_zero_of_le_zero (bound k),Nat.add_zero]
  · intro exactPaid
    refine ⟨(NativeSignedCheck.audit_iff.mp pass).1, ⟨v,r.native.replayed⟩, r.ordered, ?_⟩
    intro k
    have eq := gross k
    rw [exactPaid] at eq
    omega

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding)
    (protect : Iroha.AccountId → Bool) (m : Layout n) (l : Iroha.Ledger)
    (rows : List Segment) (v : Iroha.Ledger),
    AssetTrace.Mapped entries (invocations steps) → Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations steps)) →
    Segmented l rows v →
    audit p users s (inputs steps) allow chain enc protect m l rows (fun _ => 0) = true →
    ∃ f, Report entries users s steps allow chain enc protect m l (NativeAdmissions.prepared l (trace rows))
        f rows v (fun _ => 0) ∧ Exact m s steps l f rows v

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s steps allow chain enc protect m l rows v mapped start safe room run pass
  obtain ⟨_,f,report⟩ := (NativeSignedCheck.verified approved users s steps allow chain enc protect m l
    rows v (fun _ => 0) mapped start safe room run).mp pass
  exact ⟨f,report,exact_amounts report (fun k => Nat.eq_zero_of_le_zero (report.sideBound k))⟩

end SoraSwap.NativeExact

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeExact.next_spec, `SoraSwap.NativeExact.specs,
      `SoraSwap.NativeExact.zero, `SoraSwap.NativeExact.exact_amounts,
      `SoraSwap.NativeExact.strict_iff, `SoraSwap.NativeExact.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked exact journal quantities, supplies and specs under zero auxiliary debit limits"

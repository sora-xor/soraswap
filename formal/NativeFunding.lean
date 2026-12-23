/- SPDX-License-Identifier: Apache-2.0 -/
import NativePermits
import NativeSpending
import NativeScaleExamples
import SoraSwap.PermitFunding

/-!
One synthetic browser funding request pays a whole unit into the cover
reserve. Both audits use the same history and the same native receipt.
For this fixture the only selected credential is zero.
-/
namespace SoraSwap.NativeFunding
open AssetAccess (Entry approved origins)
open SignedFunding (root unit start output)
open BrowserFunding (accepted)
open PermitFunding (users people permit history request payment)
open NativeScaleExamples (m)
open MultiSigner (invocations)
open LedgerScale (Safe Budget)

def payer := m.key 7 0
def vault := m.key 7 1
def transfer : Iroha.LedgerEvent := .move payer vault unit

def initial : Iroha.Ledger where
  spec d := if d = m.id 7 then some (m.spec 7) else none
  bal k := if k = payer then some unit else none
  supply d := if d = m.id 7 then unit else 0
  account a := decide (a.id < 2)

def book : JointBudget.Books := fun k => if k = 0 then [accepted.val] else []
def limit (q : Nat) : JointBudget.Limits := fun _ _ => q
def audit (e : Entry) (q : Nat) :=
  SpendAudit.replay people.sha people.fields users [0] 7 0 start
    (SignerAudit.inputs (history e)) (limit q) book

def smaller : EffectAudit.Permits 2 := fun k r =>
  (permit k r).map fun _ => [⟨7, .transfer 0 1 (unit - 1)⟩]

theorem matches_initial : NativeScale.Matches m start initial := by
  constructor
  · intro a
    by_cases h : a = 7 <;> simp [start, initial, NativeScale.Layout.visible, h]
  · intro a
    simp [start, initial]
  · intro a i
    simp [start, initial, Iroha.Ledger.amount, payer]
    split <;> rfl

set_option exponentiation.threshold 512 in
theorem safe : Safe m.scale start := by
  refine ⟨SignedFunding.backed, fun _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · intro a
    change unit ∣ if a = 7 then unit else 0
    split <;> simp
  · intro a i
    change unit ∣ if a = 7 ∧ i = 0 then unit else 0
    split <;> simp
  · intro a
    change (if a = 7 then unit else 0) < 2 ^ 511 * unit
    split <;> decide +kernel

theorem budget (e : Entry) : Budget m.scale start (ScaleHistory.planned (invocations (history e))) := by
  change Budget m.scale start [payment]
  constructor
  · intro o member
    obtain rfl := List.mem_singleton.mp member
    exact Nat.dvd_refl unit
  · intro a
    have zero : LedgerScale.gross a [payment] = 0 := by
      rw [LedgerScale.gross]
      split <;> rfl
    rw [zero, Nat.add_zero]
    exact safe.capacity a

theorem ready (e : Entry) :
    ∀ row ∈ AssetHistory.journal start (invocations (history e)), NativeScale.Ready m initial row.2 := by
  change ∀ row ∈ [(e, payment)], NativeScale.Ready m initial row.2
  intro row member
  obtain rfl := List.mem_singleton.mp member
  rfl

private theorem route {e : Entry} (name : e.name = root) :
    SignerAudit.replay people.sha people.fields users (SignerAudit.inputs (history e)) = true := by
  have ok := PermitFunding.pass name
  unfold EffectAudit.accept EffectAudit.replay at ok
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

private def sample (e : Entry) (r : CanonicalRequest.Accepted) : List (SignerAudit.Input 2) :=
  [.release 0 r.val true, .invoke ⟨(request e).inv, some (0, r)⟩]

/-- The single request in the book is also the sole release and call tag.
    Leave its bytes abstract while reducing the spending calculation. -/
private theorem spending (e : Entry) (r : CanonicalRequest.Accepted) (q : Nat)
    (valid : SignerAudit.replay people.sha people.fields users (sample e r) = true) :
    SpendAudit.replay people.sha people.fields users [0] 7 0 start (sample e r) (limit q)
      (fun k => if k = 0 then [r.val] else []) = decide (unit ≤ q) := by
  rw [SpendAudit.replay, valid]
  let x := r.val
  let same := decide (x.network = x.network ∧ x.method = x.method ∧ x.path = x.path ∧
    x.pairs = x.pairs ∧ x.body = x.body ∧ x.timestamp = x.timestamp ∧ x.nonce = x.nonce)
  let consistent := (sample e r).all (SpendAudit.consistent people.sha 0 x)
  have eq : same = true := by simp [same]
  have prior : consistent = true := by
    simp only [consistent, sample, List.all_cons, List.all_nil, Bool.and_true, SpendAudit.consistent,
      x, and_self, ite_true, Bool.true_and]
    exact eq
  change ((same || false) && decide (unit ≤ q) && consistent && true && true) = _
  simp [eq, prior]

private theorem reduced (e : Entry) :
    EffectAudit.accept users start (history e) smaller = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨k, r, _, permitOk, _⟩ := EffectAudit.atCall (p := people) ok
    (l := [.observe (.send 0 (.browser BrowserExample.delivery))]) (x := request e) (r := [])
    (t := output) rfl rfl (by intro h; cases h)
  unfold smaller at permitOk
  cases alternative : permit k r.val with
  | none => rw [alternative] at permitOk; cases permitOk
  | some ops =>
    rw [alternative] at permitOk
    have different : [⟨7, .transfer 0 1 (unit - 1)⟩] ≠ ([payment] : List (Ledger.Op 2)) := by
      decide +kernel
    exact different (Option.some.inj permitOk)

/-- Both refusals keep the request, the ledger and the actual payment fixed. -/
theorem audits {e : Entry} (name : e.name = root) :
    audit e unit = true ∧ audit e (unit - 1) = false ∧
    EffectAudit.accept users start (history e) smaller = false := by
  have check (q : Nat) : audit e q = decide (unit ≤ q) := spending e accepted q (route name)
  rw [check, check]
  exact ⟨by decide +kernel, by decide +kernel, reduced e⟩

private def balances (v : Iroha.Ledger) := (v.bal payer, v.bal vault, v.supply (m.id 7))

private theorem replayed :
    (Iroha.replay [transfer] initial).toOption.map balances = some (none, some unit, unit) := by
  decide +kernel

theorem final_balances {v : Iroha.Ledger} (run : Iroha.replay [transfer] initial = .ok v) :
    v.bal payer = none ∧ v.bal vault = some unit ∧ v.supply (m.id 7) = unit := by
  have result := replayed
  rw [run] at result
  have rows : balances v = (none, some unit, unit) := Option.some.inj result
  simpa only [balances, Prod.mk.injEq] using rows

def Settled (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    EffectAudit.accept users start (history e) permit = true ∧
    audit e unit = true ∧ audit e (unit - 1) = false ∧
    EffectAudit.accept users start (history e) smaller = false ∧
    MultiSigner.ledger start (history e) = output ∧
    NativeScale.events m (AssetHistory.journal start (invocations (history e))) = [transfer] ∧
    NativeWallet.paid payer transfer = unit ∧ NativeWallet.received vault transfer = unit ∧
    NativeSpending.outgoing payer transfer = JointBudget.allowance (limit unit) book 0 ∧
    NativeSpending.Bounded users [0] 7 0 start (history e) (limit unit) book payer [transfer] ∧
    ∃ v, NativePermits.Report entries users start (history e) permit m initial v ∧
      NativePermits.Position entries users start (history e) permit m initial v [] transfer [] ∧
      Iroha.replay [transfer] initial = .ok v ∧ v.bal payer = none ∧
      v.bal vault = some unit ∧ v.supply (m.id 7) = unit

theorem settled {entries : List Entry} (ok : approved entries)
    (included : root ∈ origins entries .transfer) : Settled entries := by
  obtain ⟨e, mem, name, reachable⟩ := (AssetAccess.origins_iff _).mp included
  have mapped : AssetTrace.Mapped entries (invocations (history e)) :=
    SignedFunding.mapped_payment mem reachable accepted
  have approvedEffects := PermitFunding.pass name
  obtain ⟨approvedSpend, reduced, mismatch⟩ := audits name
  obtain ⟨v, receipt, bounded⟩ := NativeSpending.verified ok users [0] 7 0 start (history e)
    (limit unit) book m initial mapped approvedSpend matches_initial safe (budget e) (ready e)
  have report := NativePermits.of_receipt ok mapped approvedEffects matches_initial receipt
  have run : Iroha.replay [transfer] initial = .ok v := receipt.replay
  exact ⟨e, mem, name, approvedEffects, approvedSpend, reduced, mismatch, rfl, rfl, rfl, rfl,
    rfl, bounded, v, report, report.positions [] transfer [] rfl, run, final_balances run⟩

end SoraSwap.NativeFunding

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeFunding.audits, `SoraSwap.NativeFunding.settled] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked browser reserve funding, native balances and refusal under reduced permits"

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeHandlerPayment
import NativeEffectCheck

/-!
Synthetic implicit-account admission. A distinct, unregistered single-key
recipient receives one whole unit. The payer also pays a one-unit admission
fee through the burn kernel before registration and principal movement.
-/
namespace SoraSwap.NativeHandlerFee

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open NativeFunding (initial payer)
open SignedFunding (unit)
open NativeEffects (Segment)
open NativeHandlerSegments (Posting Segmented)

/-- Account 2 is new. Both accounts of the signed fixture already exist. -/
def receiver : AssetKey := ⟨⟨2⟩, payer.definition, .global⟩

def opening : Ledger :=
  { initial with
    bal := fun k => if k = payer then some (2 * unit) else none
    supply := fun d => if d = payer.definition then 2 * unit else 0 }

def fee : Admission.Fee := ⟨payer.definition, unit, none⟩

def family : Numeric.State :=
  let base := NativeHandlerPayment.family
  { base with
    admission := { base.admission with
      accountClass := fun a => if a = receiver.account then .singleKey (some 1)
        else base.admission.accountClass a
      policy := .ok (some { fee := some fee }) } }

def world : W := ⟨opening, NativeHandlerPayment.world.authz, family⟩
def payment := Transfer.exec payer.account payer receiver.account unit
def principal : LedgerEvent := .move payer receiver unit
def row : Segment := ⟨[.burn payer unit, .account receiver.account true], principal, []⟩
def allowance (q : Nat) (key : AssetKey) := if key = payer then q else 0

private def after (u : W) :=
  (u.ledger.account receiver.account, u.ledger.bal payer, u.ledger.bal receiver,
    u.ledger.supply payer.definition, u.fam.admission.createdTx,
    u.fam.admission.implicitMetadata receiver.account)

set_option maxRecDepth 6144 in
private theorem computed :
    opening.account receiver.account = false ∧
    (payment.run world).toOption.map (fun x => after x.2) =
      some (true, none, some unit, unit, 1, true) ∧
    payment.trace world = [.burn payer unit, .account receiver.account true, principal] :=
  by decide +kernel

/-- The burn occurs first. It cannot be the selected principal since
    only a transfer handler can have an event after its principal. -/
private theorem order {σ : Type} {p : Prog σ Unit} {w u : World σ} {r : Segment}
    (post : Posting p w u r) (eq : r.trace = row.trace) : r = row := by
  have kind : r.later = [] ∨ ∃ s t q, r.operation = .move s t q := by
    cases post <;> first | exact .inl rfl | exact .inr ⟨_, _, _, rfl⟩
  rcases r with ⟨before,op,later⟩
  change before ++ op :: later = [.burn payer unit, .account receiver.account true, principal] at eq
  rcases List.append_eq_cons_iff.mp eq with ⟨rfl, here⟩ | ⟨next,rfl,tail⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj here
    simp at kind
  rcases List.cons_eq_append_iff.mp tail with ⟨rfl, here⟩ | ⟨last,rfl,rest⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj here
    simp at kind
  rcases List.append_eq_singleton_iff.mp rest.symm with ⟨rfl, here⟩ | ⟨_, impossible⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj here
    rfl
  · contradiction

theorem executed :
    opening.account receiver.account = false ∧
    ∃ u : W, payment.run world = .ok ((),u) ∧ payment.trace world = row.trace ∧
      Posting payment world u row ∧ Segmented opening [row] u.ledger ∧
      u.ledger.account receiver.account = true ∧ u.ledger.bal payer = none ∧
      u.ledger.bal receiver = some unit ∧ u.ledger.supply payer.definition = unit ∧
      u.fam.admission.createdTx = 1 ∧ u.fam.admission.implicitMetadata receiver.account = true := by
  obtain ⟨new, result, events⟩ := computed
  refine ⟨new, ?_⟩
  cases ok : payment.run world with
  | error _ => simp [ok, Except.toOption] at result
  | ok pair =>
    obtain ⟨⟨⟩,u⟩ := pair
    simp only [ok, Except.toOption, Option.map_some, Option.some.injEq, after, Prod.mk.injEq] at result
    obtain ⟨r, post, trace⟩ := NativeHandlerSegments.posting (.send ..) ok
    rw [order post (trace.symm.trans events)] at post
    exact ⟨u,rfl,events,post,.cons (.issued (.send ..) ok post events) (.empty _),result⟩

theorem runs : ∃ v, Segmented opening [row] v := by
  obtain ⟨_,u,_,_,_,success,_⟩ := executed
  exact ⟨u.ledger,success⟩

/-- One positive debit belongs to admission. The second payer debit
    is the separately authorized principal. -/
theorem auxiliary (key : AssetKey) :
    NativePosting.auxiliary Native.debit key opening (NativePosting.mark [row]) =
      allowance unit key := by
  obtain ⟨_,success⟩ := runs
  have full : replay [.burn payer unit, .account receiver.account true, principal] opening =
      .ok _ := success.replayed
  obtain ⟨_,charged,tail⟩ := replay_cons_ok full
  obtain ⟨_,created,tail⟩ := replay_cons_ok tail
  obtain ⟨_,paid,_⟩ := replay_cons_ok tail
  change NativePosting.auxiliary Native.debit key opening
    [(false,.burn payer unit), (false,.account receiver.account true), (true,principal)] = _
  simp [NativePosting.auxiliary, charged, created, paid, Native.debit, allowance]

/-- Exact criterion for every expected list and every per-key limit. -/
theorem accepts_iff (expected : List LedgerEvent) (limit : AssetKey → Nat) :
    NativeEffectCheck.check opening [row] expected limit = true ↔
    expected = [principal] ∧ unit ≤ limit payer := by
  obtain ⟨_,success⟩ := runs
  rw [NativeEffectCheck.check_iff]
  constructor
  · rintro ⟨_,same,budget⟩
    exact ⟨same, by simpa [auxiliary, allowance] using budget payer⟩
  · rintro ⟨rfl,enough⟩
    refine ⟨⟨_,success.replayed⟩, rfl, fun k => ?_⟩
    by_cases eq : k = payer <;> simp [auxiliary, allowance, eq, enough]

set_option maxRecDepth 6144 in
theorem limits :
    NativeEffectCheck.check opening [row] [principal] (fun _ => 0) = false ∧
    NativeEffectCheck.check opening [row] [principal] (allowance (unit - 1)) = false ∧
    NativeEffectCheck.check opening [row] [principal] (allowance unit) = true ∧
    NativeEffectCheck.check opening [row] row.trace (allowance unit) = false := by
  decide +kernel

end SoraSwap.NativeHandlerFee

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeHandlerFee.executed, `SoraSwap.NativeHandlerFee.runs,
      `SoraSwap.NativeHandlerFee.auxiliary, `SoraSwap.NativeHandlerFee.accepts_iff,
      `SoraSwap.NativeHandlerFee.limits] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked implicit account admission fee, principal transfer and exact auxiliary limits"

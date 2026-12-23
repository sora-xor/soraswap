/- SPDX-License-Identifier: Apache-2.0 -/
import NativeHandlerPayment
import NativeEffectCheck

/-!
Synthetic ordinary registration by a domain owner, one mint, movement
of the whole issue and full burn by the new holder. The registry and
numeric handlers use separate family types with a shared ledger.
-/
namespace SoraSwap.NativeHandlerIssuance

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open Iroha.Isi.Registry
open NativeFunding (payer vault transfer)
open SignedFunding (unit)
open NativeHandlerSegments (Posting Segmented Grant)
open NativeEffects (Segment)
open NativeScaleExamples (native)

def domain : LifecycleDefinition.Domain := ("soraswap","universal")

def definition : LifecycleDefinition.Input :=
  ⟨payer.definition, "Sample", none, none, ⟨some 0⟩, 1, none, [], false, some domain⟩

private def spaces : List LifecycleNamespace.Space := [⟨0, "universal", none, 1⟩]

private def empty {α β : Type} (_ : α) : Option β := none

def registry : LifecycleDefinition.State where
  dir := ⟨spaces, [], 103, some, fun _ _ _ => 0, id⟩
  geometry := ⟨⟨2,1,none⟩, 2, some 0, some 0, none, none, some 0, some 0,
    [], [], 0, 0, spaces, spaces, [], [], 0, 0, [], false, 0⟩
  domains d := if d = domain then some payer.account else none
  definitions := empty
  definitionDomains := empty
  byDomain _ _ := false
  byOwner _ _ := false
  incarnations := empty
  homes := empty
  counts := empty
  assets _ := []
  holders _ := []
  nonzeroHolders _ := []
  aliases := empty
  bindings := empty
  beforePresent _ := false
  beforeIncarnation := empty
  network := 1
  txCallHash := some 1
  fragments := 0
  ordinal := 0
  parseDomain d s := some (d,s)
  directHash _ _ _ := 1
  incarnationHash _ _ _ _ _ := 3

abbrev R := World LifecycleDefinition.State

def opening : R := ⟨native, NativeHandlerPayment.world.authz, registry⟩

def register := LifecycleDefinition.ordinary payer.account definition
def issue := Mint.exec payer.account payer unit
def pay := Transfer.exec payer.account payer vault.account unit
def destroy := Burn.exec vault.account vault unit

private def next {σ : Type} (p : Prog σ Unit) (w : World σ) : World σ :=
  ((p.run w).toOption.map Prod.snd).getD w

def registered := LifecycleDefinition.after opening payer.account definition none

/-- The synthetic registry fixture denotes one available mint by 1.
    Owner, ledger and initial indices come from the registration result. -/
def start : W :=
  let base := NativeHandlerPayment.family
  let info := registered.fam.definitions
  let control := { base.maintenance.controls with
    owner := fun d => (info d).map (·.owner) }
  let index := { base.maintenance.indices with
    keys := registered.fam.assets payer.definition
    holder := fun _ => false
    nonzero := fun _ => false
    partition := fun _ => false
    count := fun d => (registered.fam.counts d).getD 0 }
  ⟨registered.ledger, registered.authz, { base with
    maintenance := {base.maintenance with controls := control, indices := index, height := 2}
    uid := {base.uid with assetKeys := registered.fam.assets, height := 2}
    mintability := fun d =>
      if (info d).any (fun row => row.object.mintability == 1) then .once else .never }⟩

def issued := next issue start
def sent := next pay issued
def burned := next destroy sent

def create : LedgerEvent := .define payer.definition definition.spec
def mintEvent : LedgerEvent := .mint payer unit
def burnEvent : LedgerEvent := .burn vault unit
def expected := [create, mintEvent, transfer, burnEvent]
def single (e : LedgerEvent) : Segment := ⟨[],e,[]⟩
def rows := expected.map single

/-- Actual program result and its selected event on the same world. -/
structure Executed {σ : Type} (p : Prog σ Unit) (w u : World σ) (e : LedgerEvent) : Prop where
  handler : Native.Handler p
  run : p.run w = .ok ((),u)
  trace : p.trace w = [e]
  posting : Posting p w u (single e)

theorem Executed.grant {σ : Type} {p : Prog σ Unit} {w u : World σ} {e : LedgerEvent}
    (h : Executed p w u e) : Grant w.ledger (single e) u.ledger :=
  .issued h.handler h.run h.posting h.trace

private theorem one {σ : Type} {p : Prog σ Unit} {w : World σ} {e : LedgerEvent}
    (handler : Native.Handler p) (ok : (p.run w).toOption.isSome = true)
    (events : p.trace w = [e]) : Executed p w (next p w) e := by
  have result : p.run w = .ok ((),next p w) := by
    unfold next
    cases run : p.run w with
    | error _ => simp [run, Except.toOption] at ok
    | ok x => cases x; rfl
  obtain ⟨⟨pre,op,post⟩, witness, actual⟩ := NativeHandlerSegments.posting handler result
  have eq := actual.symm.trans events
  simp [Segment.trace, List.append_eq_singleton_iff] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨handler,result,events,witness⟩

open LifecycleDefinition in
private theorem first : Executed register opening registered create := by
  have ok : register.run opening = .ok ((), registered) := by
    apply (ordinary_ok ..).mpr
    refine ⟨?_, rfl⟩
    simp only [accepted, before, human, String.contains_char_eq]
    decide +kernel
  have same : next register opening = registered := by rw [next,ok]; rfl
  rw [← same]
  apply one (p := register) (.register ..)
  · rw [ok]
    rfl
  · simp only [register, ordinary, LifecycleDefinition.register, before, human, String.contains_char_eq]
    decide +kernel

set_option maxRecDepth 8192 in
theorem executed :
    Executed register opening registered create ∧ Executed issue start issued mintEvent ∧
    Executed pay issued sent transfer ∧ Executed destroy sent burned burnEvent := by
  exact ⟨first,
    one (.mint ..) (by decide +kernel) (by decide +kernel),
    one (.send ..) (by decide +kernel) (by decide +kernel),
    one (.burn ..) (by decide +kernel) (by decide +kernel)⟩

theorem runs : Segmented native rows burned.ledger := by
  obtain ⟨definition, mint, move, burn⟩ := executed
  exact .cons definition.grant (.cons mint.grant (.cons move.grant (.cons burn.grant (.empty _))))

/-- Quantities, physical index rows, remaining mint calls and staged
    transfers, all in the worlds returned by these very programs. -/
def snapshot (w : W) :=
  (w.ledger.supply payer.definition, w.ledger.bal payer, w.ledger.bal vault,
    w.fam.maintenance.indices.keys, remaining (w.fam.mintability payer.definition),
    w.fam.transcript.pending.length)

set_option maxRecDepth 8192 in
theorem balances :
    native.spec payer.definition = none ∧
    start.ledger.spec payer.definition = some definition.spec ∧
    start.fam.maintenance.controls.owner payer.definition = some payer.account ∧
    snapshot start = (0, none, none, [], some 1, 0) ∧
    snapshot issued = (unit, some unit, none, [payer], some 0, 0) ∧
    snapshot sent = (unit, none, some unit, [vault], some 0, 1) ∧
    snapshot burned = (0, none, none, [], some 0, 1) ∧
    burned.ledger.spec payer.definition = some definition.spec := by
  repeat' constructor
  all_goals decide +kernel

private def refusal {α : Type} : Except Err α → Option Err
  | .error e => some e
  | .ok _ => none

set_option maxRecDepth 8192 in
/-- A duplicate definition, an unfunded transfer and a premature burn
    fail. Burning the whole issue does not restore the single mint. -/
theorem refused :
    refusal (register.run registered) = some .alreadyExists ∧
    refusal (pay.run start) = some .notFound ∧
    refusal (destroy.run issued) = some .policy ∧
    refusal (issue.run issued) = some .policy ∧
    refusal (issue.run burned) = some .policy := by
  simp only [register, LifecycleDefinition.ordinary, LifecycleDefinition.register,
    LifecycleDefinition.before, LifecycleDefinition.human, String.contains_char_eq]
  decide +kernel

set_option maxRecDepth 4096 in
theorem checks :
    NativeEffectCheck.check native rows expected (fun _ => 0) = true ∧
    NativeEffectCheck.check native rows [create, mintEvent, .move payer vault (2 * unit), burnEvent]
      (fun _ => 0) = false ∧
    NativeEffectCheck.check native rows [create, mintEvent, burnEvent, transfer]
      (fun _ => 0) = false := by
  decide +kernel

/-- Even an arbitrarily high auxiliary budget cannot authorize any
    different sequence of principal events for this execution. -/
theorem accepts_iff (offered : List LedgerEvent) (limit : AssetKey → Nat) :
    NativeEffectCheck.check native rows offered limit = true ↔ offered = expected := by
  have zero := (NativeEffectCheck.check_iff.mp checks.1).2.2
  rw [NativeEffectCheck.check_iff]
  exact ⟨fun h => h.2.1, fun eq => ⟨⟨_,runs.replayed⟩,eq,
    fun k => Nat.le_trans (zero k) (Nat.zero_le _)⟩⟩

end SoraSwap.NativeHandlerIssuance

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeHandlerIssuance.executed, `SoraSwap.NativeHandlerIssuance.runs,
      `SoraSwap.NativeHandlerIssuance.balances, `SoraSwap.NativeHandlerIssuance.refused,
      `SoraSwap.NativeHandlerIssuance.checks, `SoraSwap.NativeHandlerIssuance.accepts_iff] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked ordinary registration, single mint, transfer and full burn through Iroha handlers"

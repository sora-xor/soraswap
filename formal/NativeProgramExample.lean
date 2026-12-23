/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCommit
import NativeHandlerIssuance

/-!
Single synthetic store threaded through ordinary registration, mint,
transfer and a full holder burn. Compare the Once tag with a limited
budget of one and a budget of two. All calls share the very same family.
-/
namespace SoraSwap.NativeProgramExample

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open NativeProgram (Store Call perform writes run Step Executes commit schedule mints)
open NativeDirect (Row)
open Iroha.Isi.Registry
open NativeFunding (payer vault transfer)
open SignedFunding (unit)
open NativeHandlerIssuance (registry mintEvent burnEvent)

/-- Start before registration, with empty maintenance indices, no owner
    in the control table, no balance rows and both accounts present. -/
def opening : Store :=
  let base := NativeHandlerPayment.family
  let indices := {base.maintenance.indices with
    keys := [], holder := fun _ => false, nonzero := fun _ => false,
    partition := fun _ => false, count := fun _ => 0}
  let family := {base with
    maintenance := {base.maintenance with
      height := 2
      indices := indices
      controls := {base.maintenance.controls with owner := fun _ => none}}
    uid := {base.uid with assetKeys := fun _ => [], height := 2}}
  ⟨⟨NativeScaleExamples.native,NativeHandlerPayment.world.authz,family⟩,registry⟩

def definition (word : Nat) : LifecycleDefinition.Input :=
  { NativeHandlerIssuance.definition with
    name := "SALE", spec := ⟨some 28⟩, mintability := word }

def register (word : Nat) : Call := .register payer.account (definition word) none
def issue : Call := .mint payer.account payer unit
def pay : Call := .transfer payer.account payer vault.account unit
def destroy : Call := .burn vault.account vault unit
def calls (word : Nat) := [register word,issue,pay,destroy]

private def next (w : Store) (c : Call) := (perform w c).toOption.getD w

def created (word : Nat) :=
  NativeProgram.install opening
    (LifecycleDefinition.after opening.view payer.account (definition word) none)
    payer.account (definition word) ((NativeRegistration.readMint word).getD .never)
def funded (word : Nat) := next (created word) issue
def sent (word : Nat) := next (funded word) pay
def burned (word : Nat) := next (sent word) destroy

private def reason (x : Except Err Store) :=
  match x with
  | .error e => some e
  | .ok _ => none

def creation : LedgerEvent := .define payer.definition ⟨some 28⟩

def row (a : AccountId) (e : LedgerEvent) : Row := ⟨a,⟨[],e,[]⟩⟩

def rows := [row payer.account creation, row payer.account mintEvent,
  row payer.account transfer, row vault.account burnEvent]

theorem consistent : opening.consistent := MintCache.empty_coherent _ (fun _ => rfl) rfl

theorem registered {word p} (valid : NativeRegistration.readMint word = some p) :
    Step opening (register word) (row payer.account creation) (created word) := by
  have ok : (LifecycleDefinition.register payer.account (definition word) none).run opening.view =
      .ok ((),LifecycleDefinition.after opening.view payer.account (definition word) none) := by
    apply (LifecycleDefinition.register_ok ..).mpr
    refine ⟨?_,rfl⟩
    change LifecycleDefinition.accepted opening.view payer.account (definition 1) none
    simp only [LifecycleDefinition.accepted, LifecycleDefinition.before,
      LifecycleDefinition.human, String.contains_char_eq]
    decide +kernel
  apply NativeProgram.register_step _ consistent
  simp only [perform,created,show (definition word).mintability = word from rfl,valid,ok]
  rfl

private theorem posted {w c e} (prior : Store.consistent w)
    (success : (perform w c).toOption.isSome = true) (actual : writes w c = [e]) :
    Step w c (row c.actor e) (next w c) := by
  have ok : perform w c = .ok (next w c) := by
    unfold next
    cases outcome : perform w c with
    | error _ => simp [outcome, Except.toOption] at success
    | ok _ => rfl
  obtain ⟨⟨a,⟨pre,op,post⟩⟩,step⟩ := NativeProgram.step ok prior
  have same : a = c.actor := step.actor
  have eq := step.actual.symm.trans actual
  simp [NativeEffects.Segment.trace, List.append_eq_singleton_iff] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  subst a
  exact step

/-- The rows carry exact actor identities as well as ledger effects.
    The continuation begins on the store returned by the burn. -/
structure Linked (word : Nat) : Prop where
  execution : Executes opening (calls word) rows (burned word)
  continuation : ∀ rest, run opening (calls word ++ rest) = run (burned word) rest
  consistent : (burned word).consistent

structure Cycle (word left : Nat) : Prop extends Linked word where
  registered : (created word).numeric.fam.maintenance.controls.owner payer.definition = some payer.account
  budget : (created word).left payer.definition = some (left + 1)
  issue : NativeHandlerIssuance.snapshot (funded word).numeric =
    (unit, some unit, none, [payer], some left, 0)
  transfer : NativeHandlerIssuance.snapshot (sent word).numeric =
    (unit, none, some unit, [vault], some left, 1)
  burn : NativeHandlerIssuance.snapshot (burned word).numeric = (0, none, none, [], some left, 1)
  spec : (burned word).numeric.ledger.spec payer.definition = some ⟨some 28⟩

private theorem link {word p}
    (valid : NativeRegistration.readMint word = some p)
    (fund : (perform (created word) issue).toOption.isSome = true)
    (issueEvent : writes (created word) issue = [mintEvent])
    (paid : (perform (funded word) pay).toOption.isSome = true)
    (paymentEvent : writes (funded word) pay = [transfer])
    (gone : (perform (sent word) destroy).toOption.isSome = true)
    (burnedEvent : writes (sent word) destroy = [burnEvent]) : Linked word := by
  have first := registered valid
  have second := posted first.consistent fund issueEvent
  have third := posted second.consistent paid paymentEvent
  have fourth := posted third.consistent gone burnedEvent
  refine ⟨.cons first (.cons second (.cons third (.cons fourth (.empty _)))),?_,fourth.consistent⟩
  intro rest
  simp only [calls,List.cons_append,List.nil_append,run,first.ok,second.ok,third.ok,fourth.ok]
  rfl

set_option maxRecDepth 8192 in
theorem once : Cycle 1 0 := by
  constructor
  · apply link (p := .once)
    all_goals decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 8192 in
theorem limited_one : Cycle 7 0 := by
  constructor
  · apply link (p := .limited 0)
    all_goals decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 8192 in
theorem limited_two : Cycle 11 1 := by
  constructor
  · apply link (p := .limited 1)
    all_goals decide +kernel
  all_goals decide +kernel

theorem runs {word left} (h : Cycle word left) :
    run opening (calls word) = .ok (burned word) := by
  simpa only [List.append_nil,run] using h.continuation []

/-- The same amount and same ordered ledger events do not identify
    the registration policy. Only word 1 passes the Once check. -/
theorem policy :
    NativeRegistration.specWord (definition 1).spec = 29 ∧
    (register 1).standard = true ∧ (register 7).standard = false ∧
    (register 1).capacity = some 1 ∧ (register 7).capacity = some 1 ∧
    (register 11).standard = false ∧ (register 11).capacity = some 2 ∧
    (created 1).numeric.fam.mintability payer.definition = .once ∧
    (created 7).numeric.fam.mintability payer.definition = .limited 0 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Even the exact ending ledger is shared by policies that disagree on
    whether a further mint can succeed. The family holds that information. -/
theorem same_ledger :
    (burned 1).numeric.ledger = (burned 7).numeric.ledger ∧
    (burned 1).numeric.ledger = (burned 11).numeric.ledger := by
  have first := once.execution.history.segmented.replayed
  exact ⟨Except.ok.inj (first.symm.trans limited_one.execution.history.segmented.replayed),
    Except.ok.inj (first.symm.trans limited_two.execution.history.segmented.replayed)⟩

private theorem failed {x e} (h : reason x = some e) : x = .error e := by
  cases x <;> simp [reason] at h ⊢
  exact h

set_option maxRecDepth 8192 in
theorem exhausted :
    run opening (calls 1 ++ [issue]) = .error .policy ∧
    run opening (calls 7 ++ [issue]) = .error .policy := by
  rw [once.continuation,limited_one.continuation]
  constructor <;> apply failed <;> decide +kernel

/-- Count the physical mint after registration, even though final supply
    is zero. The single use has changed the live policy to Never. -/
theorem one_use :
    mints payer.definition rows.tail = 1 ∧
    (burned 1).numeric.fam.mintability payer.definition = .never := by
  have count : mints payer.definition rows.tail = 1 := by decide +kernel
  have budget := once.execution.one_use (by decide +kernel)
    (left := []) (r := row payer.account creation) (right := rows.tail) rfl
    (d := payer.definition) (spec := ⟨some 28⟩) rfl
  exact ⟨count,budget.2 count⟩

/-- The final rejected mint undoes even the registration in the same
    transaction. Retrying just the four valid calls commits them all. -/
theorem rollback :
    commit opening (calls 1 ++ [issue]) = (⟨some .policy,[]⟩,opening) ∧
    schedule opening [calls 1 ++ [issue],calls 1] =
      ([⟨some .policy,[]⟩,⟨none,calls 1⟩],burned 1) := by
  refine ⟨(NativeProgram.failed ..).mpr ⟨exhausted.1,rfl,rfl⟩,?_⟩
  rw [NativeProgram.retry exhausted.1,schedule,commit,runs once]
  rfl

/-- If the registration committed earlier, rollback instead restores the
    registered store, including the unused Once grant. A retry can mint. -/
theorem retry :
    commit (created 1) [issue,pay,destroy,issue] = (⟨some .policy,[]⟩,created 1) ∧
    schedule (created 1) [[issue,pay,destroy,issue],[issue,pay,destroy]] =
      ([⟨some .policy,[]⟩,⟨none,[issue,pay,destroy]⟩],burned 1) := by
  have reg := (registered (word := 1) (p := .once) rfl).ok
  have bad := exhausted.1
  have good := runs once
  rw [calls,List.cons_append,run,reg] at bad
  rw [calls,run,reg] at good
  change run (created 1) [issue,pay,destroy,issue] = .error .policy at bad
  change run (created 1) [issue,pay,destroy] = .ok (burned 1) at good
  refine ⟨(NativeProgram.failed ..).mpr ⟨bad,rfl,rfl⟩,?_⟩
  rw [NativeProgram.retry bad,schedule,commit,good]
  rfl

def second := next (burned 11) issue

set_option maxRecDepth 8192 in
/-- A second call succeeds only in the two-call example. A third fails. -/
theorem twice :
    Step (burned 11) issue (row payer.account mintEvent) second ∧
    run opening (calls 11 ++ [issue]) = .ok second ∧
    second.left payer.definition = some 0 ∧ second.numeric.ledger.bal payer = some unit ∧
    second.numeric.ledger.supply payer.definition = unit ∧
    run opening (calls 11 ++ [issue,issue]) = .error .policy := by
  have paid : Step (burned 11) issue (row payer.account mintEvent) second :=
    posted limited_two.consistent (by decide +kernel) (by decide +kernel)
  rw [limited_two.continuation,limited_two.continuation]
  refine ⟨paid,by rw [run,paid.ok]; rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  rw [run,paid.ok]
  apply failed
  decide +kernel

/-- A zero budget and a payload beyond u32 are malformed, as is scale 29. -/
theorem malformed :
    perform opening (register 3) = .error .malformed ∧
    perform opening (register (2^34 + 3)) = .error .malformed ∧
    perform opening (.register payer.account {(definition 1) with spec := ⟨some 29⟩} none) =
      .error .malformed := by
  repeat' apply And.intro
  all_goals apply failed
  all_goals decide +kernel

end SoraSwap.NativeProgramExample

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeProgramExample.consistent, `SoraSwap.NativeProgramExample.once,
      `SoraSwap.NativeProgramExample.limited_one, `SoraSwap.NativeProgramExample.limited_two,
      `SoraSwap.NativeProgramExample.runs, `SoraSwap.NativeProgramExample.policy,
      `SoraSwap.NativeProgramExample.same_ledger, `SoraSwap.NativeProgramExample.exhausted,
      `SoraSwap.NativeProgramExample.one_use, `SoraSwap.NativeProgramExample.rollback,
      `SoraSwap.NativeProgramExample.retry, `SoraSwap.NativeProgramExample.twice,
      `SoraSwap.NativeProgramExample.malformed] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked linked SALE registration, mint, transfer, burn, finite budgets, rollback and retry"

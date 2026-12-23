/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10GrantCheck
import NativeC10Consent
import NativeC10DelegationExample
import NativeC10PrivacyExample

/-!
Synthetic retained effects exercise the grant, payer and debit checks
on the same native transaction. The caller, stamps and public journal
are fixture inputs. Registration and browser authentication are separate.
-/
namespace SoraSwap.NativeC10PaymentExample

open Iroha (AccountId AssetKey LedgerEvent)
open Iroha.Isi.Asset.Transcript (Usage)
open Iroha.Isi.Asset.Numeric (tokenKey)
open NativeProgram (Store)
open NativeFunding (payer vault transfer)
open SignedFunding (unit)
open CodeC10HostQueue (Effect project)
open NativeC10Host.Example (layout)
open NativeC10Privacy (View attach)
open NativeC10PrivacyExample (host)
open NativeC10Consent (others cap payers)
open NativeC10DelegationExample (source absent viaRole roleBurn broad debit destroy burned pay)

def users (a : AccountId) := decide (a = payer.account ∨ a = vault.account)
def limit (_ : AssetKey) := unit
def journal (es : List (Effect 2)) := es.filterMap fun e => project e.instruction
def view (w : Store) (es : List (Effect 2)) := attach layout (fun _ => none) w (host es)
def events (tr : View 2) : Option (List LedgerEvent) :=
  match tr.outcome with
  | some ⟨none,log⟩ => some log
  | _ => none

def grants (strict : Bool) (w : Store) (es : List (Effect 2)) :=
  NativeC10GrantCheck.check strict payer.account layout (fun _ => none) w es

def protectedCall (w : Store) (es : List (Effect 2)) (tr : View 2) :=
  NativeC10Protection.check layout (others users payer.account) (cap users limit payer.account)
    w.numeric.ledger (journal es) tr

def direct (w : Store) (es : List (Effect 2)) (tr : View 2) :=
  NativeC10Protection.check layout users limit w.numeric.ledger (journal es) tr

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem payment :
    grants true source [debit] = true ∧
    events (view source [debit]) = some [transfer] ∧
    payers layout users payer.account (journal [debit]) = true ∧
    protectedCall source [debit] (view source [debit]) = true ∧
    direct source [debit] (view source [debit]) = false := by
  decide +kernel

theorem role :
    grants true roleBurn [destroy] = true ∧
    events (view roleBurn [destroy]) = some [burned] ∧
    payers layout users payer.account (journal [destroy]) = true ∧
    protectedCall roleBurn [destroy] (view roleBurn [destroy]) = true ∧
    direct roleBurn [destroy] (view roleBurn [destroy]) = false := by
  decide +kernel

theorem definitionOnly :
    events (view broad [debit]) = some [transfer] ∧
    protectedCall broad [debit] (view broad [debit]) = true ∧
    grants false broad [debit] = true ∧ grants true broad [debit] = false := by
  decide +kernel

def differentScope (name : String) :=
  viaRole ⟨name,tokenKey {payer with scope := .dataspace ⟨0⟩}⟩

theorem refused :
    grants true absent [debit] = false ∧ grants false absent [debit] = false ∧
    grants true absent [destroy] = false ∧ grants false absent [destroy] = false ∧
    grants true (differentScope "CanTransferAsset") [debit] = false ∧
    grants true (differentScope "CanBurnAsset") [destroy] = false ∧
    grants true roleBurn [debit] = false ∧ grants true source [destroy] = false := by
  decide +kernel

def secondPayer := [debit,NativeC10Example.burn]

/-- The second debit is by its own account. It passes the actor check
but the journal contains a second protected payer. -/
theorem oneCaller :
    payers layout users vault.account (journal [debit]) = false ∧
    events (view source secondPayer) = some [transfer,.burn vault unit] ∧
    grants true source secondPayer = true ∧
    protectedCall source secondPayer (view source secondPayer) = true ∧
    payers layout users payer.account (journal secondPayer) = false := by
  decide +kernel

/-- Extend the one-unit fixture to two units and two staged occurrences
in the same ordinary transcript slot. Keep the exact grant unchanged. -/
def funded : Store :=
  let n := source.numeric
  let l := {n.ledger with
    bal := fun k => if k = payer then some (2 * unit) else none
    supply := fun d => if d = payer.definition then 2 * unit else 0}
  let t := n.fam.transcript
  let size : Usage := ⟨1,2,2,1024,1024,1024⟩
  let q := {t.quota with pools := fun kind => (t.quota.pools kind).map fun p =>
    {p with intrinsic := size, block := size, construction := size}}
  let family := {n.fam with transcript := {t with quota := q}}
  {source with numeric := {n with ledger := l, fam := family}}

theorem repeated :
    grants true source [debit,debit] = false ∧
    events (view source [debit,debit]) = none ∧
    grants true funded [debit,debit] = true ∧
    events (view funded [debit,debit]) = some [transfer,transfer] ∧
    payers layout users payer.account (journal [debit,debit]) = true ∧
    protectedCall funded [debit,debit] (view funded [debit,debit]) = true := by
  decide +kernel

def balanceOnly : Store :=
  {source with numeric := {source.numeric with ledger := funded.numeric.ledger}}

def quotaOnly : Store :=
  {source with numeric := {source.numeric with fam := funded.numeric.fam}}

def failure : Except Iroha.Err Store → Option Iroha.Err
  | .error err => some err
  | .ok _ => none

theorem failed {r : Except Iroha.Err Store} {err : Iroha.Err} (h : failure r = some err) :
    r = .error err := by
  cases r <;> simp_all [failure]

/-- Each resource matters independently. The first payment succeeds,
but neither failing batch commits its first debit or its events. -/
theorem rolledBack :
    grants true balanceOnly [debit] = true ∧ grants true quotaOnly [debit] = true ∧
    NativeC10Transaction.settle layout (fun _ => none) balanceOnly [debit,debit] =
      some (balanceOnly,⟨some .policy,[]⟩) ∧
    NativeC10Transaction.settle layout (fun _ => none) quotaOnly [debit,debit] =
      some (quotaOnly,⟨some .notFound,[]⟩) := by
  have routed : NativeC10Handlers.calls layout (fun _ => none) [debit,debit] =
      some [pay,pay] := rfl
  have full : NativeProgram.run balanceOnly [pay,pay] = .error .policy := by
    apply failed
    decide +kernel
  have empty : NativeProgram.run quotaOnly [pay,pay] = .error .notFound := by
    apply failed
    decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,(NativeC10Transaction.rejected routed full).1,
    (NativeC10Transaction.rejected routed empty).1⟩

/-- Test the observer independently with an added debit at the caller.
The comparison keeps the same journal and the same retained rows. -/
def extra : View 2 := ⟨host [debit],some ⟨none,[transfer,transfer]⟩⟩

theorem capped :
    NativeC10Protection.check layout (others users payer.account) limit
      funded.numeric.ledger (journal [debit]) extra = true ∧
    cap users limit payer.account payer = 0 ∧
    protectedCall funded [debit] extra = false := by
  decide +kernel

end SoraSwap.NativeC10PaymentExample

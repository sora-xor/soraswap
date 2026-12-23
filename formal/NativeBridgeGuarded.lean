/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeExclusion
import NativeBridgeExamples

/-! Apply the ordinary-handler exclusion at the actual pre-payment
route table of each certified retirement. Keys can share an account. -/
namespace SoraSwap.NativeBridgeGuarded
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open Iroha.Isi.Asset.Numeric (W)
open NativeBridgeLink (Registry vault)
open NativeBridgeExclusion (Mirrors project reserved Excluded Ordinary)
open NativeBridgeBatch (Mandate Observation)
open NativeBridgeSteps (Snapshot Tick Authentic finish select)
open NativeBridgeReserve (Receipt)
open NativeBridgeCertificate (Listed certify)
open NativeBridgeJournal (entries)
open BridgeRetirement (Book Permit Item)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P} {o : Observation P n}
    {m : Mandate n} {s t : Book n} {v w : Snapshot P} {ms : List (Mandate n)}
    {xs : List (Tick P n)} {p : Permit n} {x : Item n} {i : Nat} {rows : List Nat}

def Blocked (b : Registry n) (p : Permit n) (u : W) :=
  Excluded u (vault b p.key).account ∧
    ∀ c : Settlement.Call n, b.localRoutes.key c.route ∈ b.keys →
      (vault b (b.localRoutes.key c.route)).account = (vault b p.key).account →
      ∀ op, Settlement.operation b.localRoutes c = some op → ¬ Ordinary b.layout u op

theorem shared (receipt : Receipt b e v s t m o) {u : W} (same : Mirrors o.prior.fam u) :
    Blocked b m.permit u := by
  have mem := reserved receipt.binding same
  refine ⟨NativeBridgeExclusion.excluded mem,?_⟩
  intro c tracked account
  have asset := (NativeBridgeLink.catalog_iff.mp receipt.catalogued).2.2 _ tracked
  apply NativeBridgeExclusion.home _ _ _ asset.2.1
  rw [asset.1]
  rw [← account] at mem
  exact mem

theorem indexed (input : Listed s rows) (auth : Authentic e w xs)
    (pass : certify b e s rows w ms xs = (t,true))
    (index : (entries w ms xs)[i]? = some (p,x)) :
    ∃ m o a z, ms[i]? = some m ∧ (select w xs)[i]? = some o ∧ m.permit = p ∧ o.item = x ∧
      Receipt b e (finish w xs) a z m o ∧
      Settlement.operation b.localRoutes x.call = none ∧
      o.later.ledger.amount (vault b p.key) < o.prior.ledger.amount (vault b p.key) ∧
      ∀ u, Mirrors o.prior.fam u → Blocked b p u := by
  have accepted := ((NativeBridgeCertificate.accepted input).mp pass).2.2.2
  obtain ⟨m,o,a,z,atM,atO,rfl,rfl,_,receipt⟩ :=
    NativeBridgeJournal.locate (NativeBridgeSteps.verified auth accepted).1 index
  have loss := receipt.binding.loss
  have positive := receipt.binding.positive
  exact ⟨_,_,_,_,atM,atO,rfl,rfl,receipt,receipt.binding.noSecond,by omega,
    fun _ same => shared receipt same⟩

open NativeBridgeExamples (book mandate ticks)
open NativeBridgeFixture (start env escrow)
open BridgeVaultExample (opening closing item)

def deposit : Settlement.Call 3 := ⟨1,5,BridgeVaultExample.unit,.send 0 123⟩
def withdraw : Settlement.Call 3 := ⟨2,6,BridgeVaultExample.unit,.receive 0 2⟩

theorem fixture (family : Iroha.Isi.Asset.Numeric.State) :
    let u := project start family
    certify book env opening [0,1] start [mandate] ticks = (closing,true) ∧
    Settlement.operation book.localRoutes item.call = none ∧
    Excluded u escrow ∧
    Settlement.operation book.localRoutes deposit = some ⟨10,.transfer 0 1 BridgeVaultExample.unit⟩ ∧
    Settlement.operation book.localRoutes withdraw = some ⟨10,.transfer 1 2 BridgeVaultExample.unit⟩ ∧
    ¬ Ordinary book.layout u ⟨10,.transfer 0 1 BridgeVaultExample.unit⟩ ∧
    ¬ Ordinary book.layout u ⟨10,.transfer 1 2 BridgeVaultExample.unit⟩ := by
  intro u
  have blocked := shared NativeBridgeExamples.receipt
    (u := u) (NativeBridgeExclusion.projected start family).1
  exact ⟨NativeBridgeExamples.certified,rfl,blocked.1,rfl,rfl,
    blocked.2 deposit (by decide) rfl _ rfl,blocked.2 withdraw (by decide) rfl _ rfl⟩

end SoraSwap.NativeBridgeGuarded

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeGuarded.shared,
      `SoraSwap.NativeBridgeGuarded.indexed,
      `SoraSwap.NativeBridgeGuarded.fixture] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked NativeBridgeGuarded under the Iroha toolchain"

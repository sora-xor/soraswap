/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeCertificate
import SoraSwap.BridgeRestart

/-! Restore the precondition for the next signed bridge operation at
each prefix of a reviewed native window. Unrelated assets keep their
balances. Every positive lock remains in the same local inventory. -/
namespace SoraSwap.NativeBridgeRestart
open Iroha Iroha.Isi.Governance.Sccp
open BridgeRetirement (Book)
open NativeBridgeBatch (Mandate)
open NativeBridgeSteps (Snapshot Tick Authentic Trace finish select)
open NativeBridgeLink (Registry vault)
open NativeBridgeCertificate (Listed Solvent certify)
open NativeBridgeRefresh (Quiet replay Report)
open BridgeRestart (install Ready keys)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w v : Snapshot P} {s t : Book n} {ms : List (Mandate n)} {xs : List (Tick P n)}
  {rows : List Nat} {view : SoraSwap.Ledger.State n}

theorem listed (ready : Ready b.localRoutes rows s) : Listed s rows :=
  fun k pos => (ready.2.2.1 k pos).1

theorem funded (initial : Ready b.localRoutes rows s)
    (before : NativeScale.Matches b.layout s.cash.ledger w.ledger)
    (valid : NativeBridgeLink.catalog b e.asset = true) :
    NativeBridgeReserve.Backed b s w.ledger := by
  obtain ⟨_,nd,localKeys⟩ := NativeBridgeLink.catalog_iff.mp valid
  apply NativeBridgeCertificate.funded_iff.mp
  simp only [NativeBridgeCertificate.funded,List.all_eq_true,decide_eq_true_eq]
  intro k mem
  rw [vault,before.balances]
  let i := b.localRoutes.vault k
  let f (j : Nat) := if b.layout.key b.xor i = vault b j then s.cash.locked j else 0
  let group := keys b.localRoutes rows b.xor i
  have upper := NativeBridgeCertificate.subset f b.keys group nd (by
    intro j member pos
    have facts := localKeys j member
    unfold f at pos
    split at pos
    · rename_i same
      have eq := b.layout.separated same
      exact List.mem_filter.mpr ⟨listed initial j pos,decide_eq_true ⟨facts.2.1,facts.1,eq.symm⟩⟩
    · contradiction)
  have same : group.map f = group.map s.cash.locked := by
    apply List.map_congr_left
    intro j inGroup
    have account := (of_decide_eq_true (List.mem_filter.mp inGroup).2).2.2
    simp [f,vault,account]
  rw [same] at upper
  exact Nat.le_trans upper (initial.2.2.2 b.xor i)

theorem restored (h : Trace b e v s w ms xs t) (initial : Ready b.localRoutes rows s)
    (unchanged : ∀ a, a ≠ b.xor → view.balance a = s.cash.ledger.balance a)
    (safe : SoraSwap.Ledger.Backed view) (cover : Solvent b t view) :
    Ready b.localRoutes rows (install t view) := by
  refine BridgeRestart.resume (NativeBridgeJournal.localTrace h) initial safe unchanged ?_
  intro i
  let group := keys b.localRoutes rows b.xor i
  have members : ∀ k ∈ group, b.localRoutes.asset k = b.xor ∧ b.localRoutes.vault k = i := by
    intro k mem
    exact (of_decide_eq_true (List.mem_filter.mp mem).2).2
  have enough := cover i group (initial.2.1.filter _) (fun k mem => (members k mem).1)
  have same : group.map t.cash.locked =
      group.map (fun k => if b.layout.key b.xor i = vault b k then t.cash.locked k else 0) := by
    apply List.map_congr_left
    intro k mem
    simp [vault,(members k mem).2]
  rw [same]
  exact enough

def checkpoint (b : Registry n) (e : Env P) (s t : Book n) (ms : List (Mandate n)) :=
  install t (replay b e s.cash.ledger ms)

theorem close (h : Trace b e v s w ms xs t) (initial : Ready b.localRoutes rows s)
    (before : NativeScale.Matches b.layout s.cash.ledger w.ledger)
    (quiet : Quiet b w xs) (all : NativeBridgeCertificate.Complete b s)
    (backed : NativeBridgeReserve.Backed b s w.ledger)
    (legs : NativeBridgeRefresh.check b e ms = true) :
    Ready b.localRoutes rows (checkpoint b e s t ms) ∧
    NativeScale.Matches b.layout (checkpoint b e s t ms).cash.ledger (finish w xs).ledger := by
  have report := NativeBridgeRefresh.report h quiet before
  have solvent := NativeBridgeCertificate.solvent (NativeBridgeCertificate.complete h all)
    (NativeBridgeWindow.preserves h backed).1 report.matched
  exact ⟨restored h initial report.unchanged ((report.backed_iff initial.1).mpr legs) solvent,
    report.matched⟩

theorem verified (initial : Ready b.localRoutes rows s) (auth : Authentic e w xs)
    (ok : certify b e s rows w ms xs = (t,true)) (quiet : Quiet b w xs)
    (before : NativeScale.Matches b.layout s.cash.ledger w.ledger) :
    Ready b.localRoutes rows (checkpoint b e s t ms) ∧
    NativeScale.Matches b.layout (checkpoint b e s t ms).cash.ledger (finish w xs).ledger := by
  obtain ⟨all,backed,legs,pass⟩ := (NativeBridgeCertificate.accepted (listed initial)).mp ok
  exact close (NativeBridgeSteps.verified auth pass).1 initial before quiet all backed
    (NativeBridgeRefresh.check_iff.mpr legs)

theorem prefixes (initial : Ready b.localRoutes rows s) (auth : Authentic e w xs)
    (ok : certify b e s rows w ms xs = (t,true)) (quiet : Quiet b w xs)
    (before : NativeScale.Matches b.layout s.cash.ledger w.ledger) (i : Nat) :
    let first := xs.take i
    let paid := ms.take (select w first).length
    ∃ z, Trace b e (finish w xs) s w paid first z ∧
      Ready b.localRoutes rows (checkpoint b e s z paid) ∧
      NativeScale.Matches b.layout (checkpoint b e s z paid).cash.ledger (finish w first).ledger := by
  obtain ⟨all,backed,legs,pass⟩ := (NativeBridgeCertificate.accepted (listed initial)).mp ok
  obtain ⟨z,path,_⟩ := NativeBridgeWindow.prefixes auth pass backed i
  exact ⟨z,path,close path initial before (quiet.take i) all backed
    (NativeBridgeRefresh.check_iff.mpr fun m mem => legs m (List.mem_of_mem_take mem))⟩

end SoraSwap.NativeBridgeRestart

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeRestart.listed,
      `SoraSwap.NativeBridgeRestart.funded,
      `SoraSwap.NativeBridgeRestart.restored,
      `SoraSwap.NativeBridgeRestart.close,
      `SoraSwap.NativeBridgeRestart.verified,
      `SoraSwap.NativeBridgeRestart.prefixes] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"


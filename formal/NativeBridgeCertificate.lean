/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeRefresh
import NativeBridgeJournal

/-! Joint review for a closed ledger view. The caller supplies the finite
inventory of positive locks from the opening snapshot. The review checks
coverage of every XOR lock, aggregate funding and visible credit legs.
The proof quantifies over arbitrary subsets of XOR obligations. -/
namespace SoraSwap.NativeBridgeCertificate
open Iroha Iroha.Isi.Governance.Sccp
open BridgeRetirement (Book)
open NativeBridgeBatch (Mandate)
open NativeBridgeSteps (Snapshot Tick Trace Authentic select finish review)
open NativeBridgeLink (Registry vault)
open NativeBridgeReserve (Backed held sumLocks)
open NativeBridgeRefresh (Quiet replay)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w v : Snapshot P} {s t : Book n} {ms : List (Mandate n)}
  {xs : List (Tick P n)} {rows : List Nat} {l : Iroha.Ledger}

def Listed (s : Book n) (rows : List Nat) :=
  ∀ k, 0 < s.cash.locked k → k ∈ rows

def Complete (b : Registry n) (s : Book n) :=
  ∀ k, b.localRoutes.asset k = b.xor → 0 < s.cash.locked k → k ∈ b.keys

def covered (b : Registry n) (s : Book n) (rows : List Nat) :=
  rows.all fun k => decide (b.localRoutes.asset k = b.xor → 0 < s.cash.locked k → k ∈ b.keys)

def funded (b : Registry n) (s : Book n) (l : Iroha.Ledger) :=
  b.keys.all fun k => decide (held b s (vault b k) ≤ l.amount (vault b k))

def certify (b : Registry n) (e : Env P) (s : Book n) (rows : List Nat) (w : Snapshot P)
    (ms : List (Mandate n)) (xs : List (Tick P n)) :=
  if covered b s rows && funded b s w.ledger && NativeBridgeRefresh.check b e ms
  then review b e s w ms xs else (s,false)

theorem covered_iff (input : Listed s rows) : covered b s rows = true ↔ Complete b s := by
  simp only [covered,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ok k asset pos => ok k (input k pos) asset pos,fun full k _ => full k⟩

theorem funded_iff : funded b s l = true ↔ Backed b s l := by
  simp only [funded,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun ok a => ?_,fun safe _ _ => safe _⟩
  by_cases existsKey : ∃ k ∈ b.keys, a = vault b k
  · obtain ⟨k,mem,rfl⟩ := existsKey
    exact ok k mem
  · have outside : ∀ k ∈ b.keys, a ≠ vault b k :=
      fun k member eq => existsKey ⟨k,member,eq⟩
    rw [held,NativeBridgeReserve.absent outside]
    exact Nat.zero_le _

theorem accepted (input : Listed s rows) :
    certify b e s rows w ms xs = (t,true) ↔ Complete b s ∧ Backed b s w.ledger ∧
      (∀ m ∈ ms, NativeBridgeSnapshot.Covered b e m) ∧ review b e s w ms xs = (t,true) := by
  unfold certify
  rw [← covered_iff input,← funded_iff,← NativeBridgeRefresh.check_iff]
  split <;> simp_all [Bool.and_eq_true]

theorem retained (fail : certify b e s rows w ms xs = (t,false)) : t = s := by
  unfold certify at fail
  split at fail
  · exact NativeBridgeSteps.rollback fail
  · exact (Prod.mk.inj fail).1.symm

theorem complete (h : Trace b e v s w ms xs t) (all : Complete b s) : Complete b t := by
  intro k same positive
  have eq := (NativeBridgeJournal.localTrace h).cash.2.2.2 k
  exact all k same (by omega)

/-- A duplicate-free selection cannot consume more than an inventory
    covering all its positive terms. Zero entries may be absent. -/
theorem subset (f : Nat → Nat) (xs ys : List Nat) (nd : xs.Nodup)
    (inc : ∀ k ∈ xs, 0 < f k → k ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    by_cases pos : 0 < f x
    · obtain ⟨as,bs,rfl⟩ := List.mem_iff_append.mp (inc x List.mem_cons_self pos)
      have tail := ih (as ++ bs) rest (by
        intro k mem value
        have hit := inc k (List.mem_cons_of_mem x mem) value
        have diff : k ≠ x := fun eq => fresh (eq ▸ mem)
        simpa [diff] using hit)
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at tail ⊢
      omega
    · have tail := ih ys rest (fun k mem => inc k (List.mem_cons_of_mem x mem))
      omega

def Solvent (b : Registry n) (s : Book n) (view : SoraSwap.Ledger.State n) :=
  ∀ (i : Fin n) (ks : List Nat), ks.Nodup → (∀ k ∈ ks, b.localRoutes.asset k = b.xor) →
    sumLocks b s (b.layout.key b.xor i) ks ≤ view.balance b.xor i

theorem solvent {view : SoraSwap.Ledger.State n} (all : Complete b s) (safe : Backed b s l)
    (matched : NativeScale.Matches b.layout view l) : Solvent b s view := by
  intro i ks nd coins
  rw [← matched.balances]
  refine Nat.le_trans (subset _ ks b.keys nd ?_) (safe _)
  intro k mem pos
  apply all k (coins k mem)
  split at pos <;> omega

theorem prefixes (input : Listed s rows) (auth : Authentic e w xs)
    (ok : certify b e s rows w ms xs = (t,true)) (quiet : Quiet b w xs)
    (before : NativeScale.Matches b.layout s.cash.ledger w.ledger)
    (safe : SoraSwap.Ledger.Backed s.cash.ledger) (i : Nat) :
    let first := xs.take i
    let paid := ms.take (select w first).length
    let view := replay b e s.cash.ledger paid
    ∃ z, Trace b e (finish w xs) s w paid first z ∧ Complete b z ∧
      NativeScale.Matches b.layout view (finish w first).ledger ∧
      SoraSwap.Ledger.Backed view ∧ Solvent b z view := by
  obtain ⟨all,backed,legs,pass⟩ := (accepted input).mp ok
  obtain ⟨z,path,_,paid,_⟩ := NativeBridgeWindow.prefixes auth pass backed i
  have full := complete path all
  have shown := (NativeBridgeRefresh.prefixes auth pass quiet before i).matched
  exact ⟨z,path,full,shown,NativeBridgeRefresh.allBacked auth pass quiet before safe
    (NativeBridgeRefresh.check_iff.mpr legs) i,solvent full paid shown⟩

end SoraSwap.NativeBridgeCertificate

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeCertificate.covered_iff,
      `SoraSwap.NativeBridgeCertificate.funded_iff,
      `SoraSwap.NativeBridgeCertificate.accepted,
      `SoraSwap.NativeBridgeCertificate.retained,
      `SoraSwap.NativeBridgeCertificate.complete,
      `SoraSwap.NativeBridgeCertificate.subset,
      `SoraSwap.NativeBridgeCertificate.solvent,
      `SoraSwap.NativeBridgeCertificate.prefixes] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"


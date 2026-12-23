/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSponsor
import SoraSwap.SponsorTrace
import SoraSwap.SponsorVisibility

/-! Native realization for interleaved vault and fee movements. The
native key mapping must identify the intended global slots. The
result relates custody to claims across the full ordered trace. -/
namespace SoraSwap.NativeSponsorVault

open SigningFiles (Bytes)
open SponsorPayment (Store)
open SponsorCycle (Entry History incoming outgoing increment burn assigned retained Separate)
open SponsorTrace (trace)
open SponsorPool (liabilities Backed)
open NativeScale (Matches Ready)
open NativeSponsor (custody)

variable {n : Nat} {m : NativeScale.Layout n} {l : FeeLedger.Layout n}
  {ps : List Bytes} {s u : Store n} {xs : List (Entry n)} {w v : Iroha.Ledger} {r : Bytes → Nat}

def events (m : NativeScale.Layout n) (xs : List (Entry n)) := (trace xs).map m.event

theorem agree (ok : History l ps s xs u) (prior : Matches m s.ledger w)
    (live : Iroha.replay (events m xs) w = .ok v) :
    Matches m u.ledger v ∧ v.account = w.account :=
  NativeTransactionFees.batch prior (SponsorTrace.reconstruct ok) live

theorem realize (ok : History l ps s xs u) (prior : Matches m s.ledger w)
    (safe : LedgerScale.Safe m.scale s.ledger)
    (aligned : ∀ o ∈ trace xs, LedgerScale.Aligned m.scale o)
    (ready : ∀ o ∈ trace xs, Ready m w o) :
    LedgerScale.Safe m.scale u.ledger ∧
    ∃ v, Iroha.replay (events m xs) w = .ok v ∧ Matches m u.ledger v ∧ v.account = w.account := by
  obtain ⟨checked,endSafe⟩ := SponsorTrace.scale ok safe aligned
  exact ⟨endSafe,NativeScale.batch prior safe ready checked⟩

theorem reconciliation (ok : History l ps s xs u) (prior : Matches m s.ledger w)
    (live : Iroha.replay (events m xs) w = .ok v) (unique : ps.Nodup)
    (p a : Bytes) (window : SponsorCapacity.Window) :
    custody m l a v + liabilities ps s.book a + (xs.map (assigned a)).sum =
      custody m l a w + liabilities ps u.book a + (xs.map (retained a)).sum ∧
    (u.book p a).vault + (xs.map (outgoing p a)).sum =
      (s.book p a).vault + (xs.map (incoming p a)).sum ∧
    (u.book p a).spent window = (s.book p a).spent window + (xs.map (increment p a window)).sum ∧
    v.supply (m.id (l.index a)) + (xs.map (burn a)).sum = w.supply (m.id (l.index a)) := by
  have final := (agree ok prior live).1
  unfold custody
  rw [final.balances,prior.balances,final.supply,prior.supply]
  exact ⟨SponsorCycle.pool ok unique a,SponsorCycle.totals ok p a window⟩

theorem preservation (ok : History l ps s xs u) (prior : Matches m s.ledger w)
    (live : Iroha.replay (events m xs) w = .ok v) (unique : ps.Nodup)
    (separate : ∀ e ∈ xs, Separate e)
    (start : ∀ a, liabilities ps s.book a + r a ≤ custody m l a w) (a : Bytes) :
    liabilities ps u.book a + r a ≤ custody m l a v := by
  have pool : Backed l ps r s := by
    intro b
    simpa only [custody,prior.balances,SponsorPool.held] using start b
  unfold custody
  rw [(agree ok prior live).1.balances]
  exact SponsorCycle.preserved ok unique separate pool a

theorem endpoints {h : SponsorMandate.Context n} {c : SponsorMandate.Call}
    (posted : SponsorVault.Posted h c s u) (prior : Matches m s.ledger w)
    (live : (m.event (SponsorMandate.op h c)).apply w = .ok v) :
    SponsorVisibility.visible h c s = some
      (SponsorVault.row (SponsorVault.current u.book c),
       v.amount (m.key (h.layout.index c.key.asset) (SponsorMandate.source h c.action)),
       v.amount (m.key (h.layout.index c.key.asset) (SponsorMandate.target h c.action))) := by
  have final := (NativeScale.agree prior posted.movement live).1
  rw [SponsorVisibility.visible,SponsorVault.paired.mpr posted,final.balances,final.balances]
  rfl

end SoraSwap.NativeSponsorVault

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeSponsorVault.agree, `SoraSwap.NativeSponsorVault.realize,
      `SoraSwap.NativeSponsorVault.reconciliation, `SoraSwap.NativeSponsorVault.preservation,
      `SoraSwap.NativeSponsorVault.endpoints] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked sponsor vault replay, backing and endpoint observations."

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeScale
import NativeStored
import SoraSwap.FeeOwner

/-! Reconcile exactly the authority-paid movements with Iroha ledger
events. Keep the zero storage transfer in the native trace. Other
handler events, including implicit-account admission, require their
own evidence and cannot silently enter this trace. -/
namespace SoraSwap.NativeTransactionFees

open SigningFiles (Bytes)
open FeeLedger (Layout Storage Owned ops storage paid received)
open FeeLimits (Bill allowed part charges)
open ManifestFees (Charge Canonical total)
open Ledger (Op State Admit run)
open NativeScale (Matches Ready)
open Iroha (LedgerEvent)

variable {n : Nat}

def initial (m : NativeScale.Layout n) (l : Layout n) : Option Storage → List LedgerEvent
  | none => []
  | some p => if p.amount = 0 then
      [.move (m.key (l.index p.asset) l.pinPayer) (m.key (l.index p.asset) l.treasury) 0]
    else []

def events (m : NativeScale.Layout n) (l : Layout n) (p : Option Storage) (b : Bill) :=
  initial m l p ++ (ops l p b).map m.event

def wallet (m : NativeScale.Layout n) (l : Layout n) (who a : Bytes) (w : Iroha.Ledger) :=
  FeeOwner.sum l who fun i => w.amount (m.key (l.index a) i)

variable {m : NativeScale.Layout n} {l : Layout n} {p : Option Storage} {b : Bill}
  {who : Bytes} {ls : List Charge} {auth : Admit n} {s t : State n}
  {w v u : Iroha.Ledger}

theorem retained_zero (m : NativeScale.Layout n) (l : Layout n) (a : Bytes) (b : Bill) :
    events m l (some ⟨a,0⟩) b =
      .move (m.key (l.index a) l.pinPayer) (m.key (l.index a) l.treasury) 0 ::
      events m l none b := by
  simp [events,initial,ops]

theorem source (prior : Matches m s w) (zero : Iroha.replay (initial m l p) w = .ok u) :
    Matches m s u ∧ u.account = w.account := by
  cases p with
  | none => cases zero; exact ⟨prior,rfl⟩
  | some st =>
    simp only [initial] at zero
    split at zero
    · obtain ⟨mid,move,rest⟩ := Iroha.replay_cons_ok zero
      cases rest
      obtain ⟨_,_,_,_,_,supply,spec,accounts,amount⟩ := Iroha.Ledger.move_ok move
      refine ⟨⟨by rw [spec]; exact prior.spec,by rw [supply]; exact prior.supply,?_⟩,accounts⟩
      intro a i
      rw [amount,← prior.balances a i]
      split <;> simp <;> grind
    · cases zero
      exact ⟨prior,rfl⟩

theorem batch {xs : List (Op n)} (prior : Matches m s w) (ok : run auth s xs = some t)
    (native : Iroha.replay (xs.map m.event) w = .ok v) :
    Matches m t v ∧ v.account = w.account := by
  induction xs generalizing s w with
  | nil => cases ok; cases native; exact ⟨prior,rfl⟩
  | cons o xs ih =>
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨next,move,done⟩ := Iroha.replay_cons_ok native
    obtain ⟨start,account⟩ := NativeScale.agree prior first move
    obtain ⟨last,same⟩ := ih start rest done
    exact ⟨last,same.trans account⟩

theorem agree (prior : Matches m s w) (ok : run auth s (ops l p b) = some t)
    (native : Iroha.replay (events m l p b) w = .ok v) :
    Matches m t v ∧ v.account = w.account := by
  rw [events,Iroha.replay_append] at native
  cases start : Iroha.replay (initial m l p) w with
  | error e => simp [start] at native
  | ok mid =>
    rw [start] at native
    obtain ⟨same,account⟩ := source prior start
    obtain ⟨last,finish⟩ := batch same ok native
    exact ⟨last,finish.trans account⟩

theorem realize (prior : Matches m s w) (safe : LedgerScale.Safe m.scale s)
    (zero : Iroha.replay (initial m l p) w = .ok u)
    (ready : ∀ o ∈ ops l p b, Ready m w o)
    (ok : run (LedgerScale.checked m.scale auth) s (ops l p b) = some t) :
    ∃ v, Iroha.replay (events m l p b) w = .ok v := by
  obtain ⟨same,account⟩ := source prior zero
  have destinations : ∀ o ∈ ops l p b, Ready m u o := by
    intro o mem
    have h := ready o mem
    unfold Ready at h ⊢
    cases x : o.action <;> simp [x,account] at h ⊢ <;> assumption
  obtain ⟨v,live,_⟩ := NativeScale.batch same safe destinations ok
  exact ⟨v,by rw [events,Iroha.replay_append,zero]; exact live⟩

structure Receipt (m : NativeScale.Layout n) (l : Layout n) (who : Bytes)
    (p : Option Storage) (b : Bill) (ls : List Charge) (s t : State n)
    (w v : Iroha.Ledger) : Prop where
  matchesStart : Matches m s w
  matchesEnd : Matches m t v
  accounts : v.account = w.account
  cells : ∀ a i, let k := m.key (l.index a) i
    v.bal k = NativeStored.cell (t.balance (l.index a) i)
      ((events m l p b).foldl (NativeStored.flag k) (w.bal k).isSome)
  supply : ∀ a, v.supply (m.id (l.index a)) + part b.nexusAsset a b.nexusAmount =
    w.supply (m.id (l.index a))
  exact : ∀ a, wallet m l who a v + (storage p a + total a (charges b)) =
    wallet m l who a w + FeeOwner.credit l who p b a
  loss : ∀ a, wallet m l who a w ≤ wallet m l who a v + storage p a + total a ls
  other : ∀ i, l.owner i ≠ who → ∀ a, v.amount (m.key (l.index a) i) =
    w.amount (m.key (l.index a) i) + received l p b a i

theorem wallet_eq (prior : Matches m s w) (l : Layout n) (who a : Bytes) :
    wallet m l who a w = FeeOwner.balance l who s a := by
  exact congrArg (FeeOwner.sum l who) (funext (prior.balances (l.index a)))

theorem reconcile (prior : Matches m s w) (ok : run auth s (ops l p b) = some t)
    (native : Iroha.replay (events m l p b) w = .ok v) (owned : Owned l who p)
    (canonical : Canonical ls) (pass : allowed ls b = true) :
    Receipt m l who p b ls s t w v := by
  obtain ⟨last,accounts⟩ := agree prior ok native
  have proof := FeeOwner.effects ok owned canonical pass
  refine ⟨prior,last,accounts,?_,?_,?_,?_,?_⟩
  · intro a i
    dsimp only
    rw [NativeStored.balance native,last.balances]
  · intro a
    rw [last.supply,prior.supply]
    exact proof.supply a
  · intro a
    rw [wallet_eq last,wallet_eq prior]
    exact proof.exact a
  · intro a
    rw [wallet_eq last,wallet_eq prior]
    exact proof.loss a
  · intro i other a
    rw [last.balances,prior.balances]
    exact proof.other i other a

theorem positive (prior : Matches m s w) (safe : LedgerScale.Safe m.scale s)
    (nonzero : ∀ x, p = some x → 0 < x.amount)
    (ready : ∀ o ∈ ops l p b, Ready m w o)
    (ok : run (LedgerScale.checked m.scale auth) s (ops l p b) = some t)
    (owned : Owned l who p) (canonical : Canonical ls) (pass : allowed ls b = true) :
    ∃ v, Iroha.replay (events m l p b) w = .ok v ∧ Receipt m l who p b ls s t w v := by
  have base : Iroha.replay (initial m l p) w = .ok w := by
    cases p with
    | none => rfl
    | some p => simp [initial, Nat.ne_of_gt (nonzero p rfl),Iroha.replay]
  obtain ⟨v,live⟩ := realize prior safe base ready ok
  exact ⟨v,live,reconcile prior ok live owned canonical pass⟩

end SoraSwap.NativeTransactionFees

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeTransactionFees.retained_zero, `SoraSwap.NativeTransactionFees.source,
      `SoraSwap.NativeTransactionFees.batch, `SoraSwap.NativeTransactionFees.agree,
      `SoraSwap.NativeTransactionFees.realize, `SoraSwap.NativeTransactionFees.wallet_eq,
      `SoraSwap.NativeTransactionFees.reconcile, `SoraSwap.NativeTransactionFees.positive] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked native fee balances, supply and stored rows"

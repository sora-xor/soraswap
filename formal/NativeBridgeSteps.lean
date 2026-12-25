/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeReserve

/-!
A stricter review of a retirement interval. Give each native transition
a boundary. Every other recorded transition must leave each tracked vault
at least as well funded. This restriction is for the single-settlement
certificate. Intervals containing refunds or unrelated vault withdrawals
may need a separate review.
-/
namespace SoraSwap.NativeBridgeSteps
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation Evidence)
open BridgeRetirement (Book Item Permit Retired)
open BridgeClaims (units)
open NativeScale (Layout)
set_option Elab.async false
open NativeBridgeLink (Registry vault link catalog)
open NativeBridgeBatch (Captured)
open NativeBridgeReserve (Receipt)

abbrev Snapshot (P : Type) := World (State P)

inductive Tick (P : Type) (n : Nat) where
  | other (next : Snapshot P)
  | paid (item : Item n) (next : Snapshot P)

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w u v : Snapshot P} {s t : Book n} {m : Mandate n}
  {ms : List (Mandate n)} {xs : List (Tick P n)}

def finish : Snapshot P → List (Tick P n) → Snapshot P
  | w,[] => w
  | _,.other u :: xs | _,.paid _ u :: xs => finish u xs

def select : Snapshot P → List (Tick P n) → List (Observation P n)
  | _,[] => []
  | _,.other u :: xs => select u xs
  | w,.paid x u :: xs => ⟨w,u,x⟩ :: select u xs

/-- One transition per tick. Observation authenticity and capture
    completeness are external. There is no Reach gap inside a tick. -/
inductive Authentic (e : Env P) : Snapshot P → List (Tick P n) → Prop where
  | nil (w : Snapshot P) : Authentic e w []
  | other {w u : Snapshot P} {xs : List (Tick P n)} (movement : Moves e w u) (tail : Authentic e u xs) :
      Authentic e w (.other u :: xs)
  | paid {w u : Snapshot P} {xs : List (Tick P n)} {x : Item n} (release : NativeBridgePayout.Release e w x.paid u)
      (tail : Authentic e u xs) : Authentic e w (.paid x u :: xs)

theorem extend {os : List (Observation P n)} (move : Moves e w u)
    (h : Captured e u os v) : Captured e w os v := by
  cases h with
  | nil gap => exact .nil (NativeBridgePayout.join (.step .start move) gap)
  | cons gap one rest => exact .cons (NativeBridgePayout.join (.step .start move) gap) one rest

theorem Authentic.capture (auth : Authentic e w xs) :
    Captured e w (select w xs) (finish w xs) := by
  induction auth with
  | nil => exact .nil .start
  | paid h _ ih => exact .cons .start h ih
  | other move _ ih => exact extend move ih

def steady (b : Registry n) (l r : Iroha.Ledger) :=
  b.keys.all fun k => decide (l.amount (vault b k) ≤ r.amount (vault b k))

theorem steady_iff {l r : Iroha.Ledger} :
    steady b l r = true ↔ ∀ k ∈ b.keys, l.amount (vault b k) ≤ r.amount (vault b k) := by
  simp [steady]

/-- A gross release cannot be omitted from the list of payments by
    marking its step as ordinary. Later replenishment has no bearing. -/
theorem noSkip {x : BridgeClaims.Payout} {r : Route} {k : Nat}
    (h : NativeBridgePayout.Release e w x u)
    (route : w.fam.routes.get x.network = some r) (unique : r.revs.Keyed)
    (mem : k ∈ b.keys) (eq : vault b k = escrowKey e x.network r) :
    steady b w.ledger u.ledger = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have funds := steady_iff.mp ok k mem
  rw [eq] at funds
  have loss := (h.debit route unique).2
  have pos := (BridgeClaims.positive x).mpr h.positive
  omega

def track (b : Registry n) (e : Env P) :
    Snapshot P → List (Mandate n) → List (Tick P n) → Bool
  | _,ms,[] => ms.isEmpty
  | w,ms,.other u :: xs => steady b w.ledger u.ledger && track b e u ms xs
  | _,[],.paid _ _ :: _ => false
  | w,m::ms,.paid x u :: xs => link b e.asset m && NativeBridgeCredits.check e m ⟨w,u,x⟩ &&
      track b e u ms xs

def review (b : Registry n) (e : Env P) (s : Book n) (w : Snapshot P)
    (ms : List (Mandate n)) (xs : List (Tick P n)) :=
  if catalog b e.asset && track b e w ms xs then
    NativeBridgeBatch.review e b.localRoutes b.xor s ms (select w xs)
  else (s,false)

theorem accepted : review b e s w ms xs = (t,true) ↔
    catalog b e.asset = true ∧ track b e w ms xs = true ∧
    NativeBridgeBatch.review e b.localRoutes b.xor s ms (select w xs) = (t,true) := by
  unfold review
  split <;> simp_all [Bool.and_eq_true]

theorem rollback (fail : review b e s w ms xs = (t,false)) : t = s := by
  unfold review at fail
  split at fail
  · exact NativeBridgeBatch.retained fail
  · exact (Prod.mk.inj fail).1.symm

/-- Every mandate in a reviewed interval has a route that pays the
    registry's XOR. The batch review cannot see this on its own. -/
theorem assets (tracked : track b e w ms xs = true) :
    ∀ m ∈ ms, e.asset m.network = b.layout.id b.xor := by
  induction xs generalizing w ms with
  | nil => cases ms with
    | nil => exact nofun
    | cons => contradiction
  | cons tick rest ih =>
    cases tick with
    | other u => exact ih (Bool.and_eq_true_iff.mp tracked).2
    | paid x u =>
      cases ms with
      | nil => contradiction
      | cons a tail =>
        simp only [track,Bool.and_eq_true] at tracked
        intro m mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact NativeBridgeLink.pays tracked.1.1
        · exact ih tracked.2 m later

inductive Trace (b : Registry n) (e : Env P) (v : Snapshot P) :
    Book n → Snapshot P → List (Mandate n) → List (Tick P n) → Book n → Prop where
  | nil (s : Book n) (w : Snapshot P) : Trace b e v s w [] [] s
  | other {s t : Book n} {w u : Snapshot P} {ms : List (Mandate n)} {xs : List (Tick P n)}
      (clean : steady b w.ledger u.ledger = true)
      (tail : Trace b e v s u ms xs t) : Trace b e v s w ms (.other u :: xs) t
  | paid {s t z : Book n} {w u : Snapshot P} {m : Mandate n} {ms : List (Mandate n)}
      {x : Item n} {xs : List (Tick P n)} (one : Receipt b e v s t m ⟨w,u,x⟩)
      (tail : Trace b e v t u ms xs z) : Trace b e v s w (m :: ms) (.paid x u :: xs) z

theorem collect (valid : catalog b e.asset = true) (tracked : track b e w ms xs = true)
    (localCalls : BridgeRetirement.Trace b.localRoutes b.xor s (ms.map Mandate.permit)
      ((select w xs).map Observation.item) t)
    (each : ∀ a o, (a,o) ∈ ms.zip (select w xs) → Evidence e b.localRoutes b.xor v a o) :
    Trace b e v s w ms xs t := by
  induction xs generalizing w s ms with
  | nil =>
    cases ms with
    | nil => cases localCalls; exact .nil _ _
    | cons => contradiction
  | cons tick rest ih =>
    cases tick with
    | other u =>
      obtain ⟨clean,seen⟩ := Bool.and_eq_true_iff.mp tracked
      exact .other clean (ih seen localCalls each)
    | paid x u =>
      cases ms with
      | nil => contradiction
      | cons a tail =>
        simp only [track,Bool.and_eq_true] at tracked
        obtain ⟨⟨assigned,direct⟩,more⟩ := tracked
        cases localCalls with
        | more one following =>
          exact .paid ⟨valid,assigned,one,each a ⟨w,u,x⟩ List.mem_cons_self,direct⟩
            (ih more following (fun _ _ hit => each _ _ (List.mem_cons_of_mem _ hit)))

theorem verified (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true)) :
    Trace b e (finish w xs) s w ms xs t ∧
    t.cash.ledger = s.cash.ledger ∧
    (BridgeRetirement.burned (ms.map Mandate.permit)).Nodup ∧
    (BridgeRetirement.messages (ms.map Mandate.permit)).Nodup := by
  obtain ⟨valid,tracked,pass⟩ := accepted.mp ok
  obtain ⟨_,h,_,every⟩ := NativeBridgeBatch.verified auth.capture pass
  exact ⟨collect valid tracked h every,h.cash.1,h.burns.2.1,h.consumed.2.1⟩

/-- The native debits in the registry's XOR match the XOR reserves retired
    under each local key. The review itself supplies the coin premise. -/
theorem reconciled (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true)) (k : Nat) :
    t.cash.locked k + NativeBridgeBatch.debits (b.layout.id b.xor) ms (select w xs) k =
      s.cash.locked k := by
  obtain ⟨_,tracked,pass⟩ := accepted.mp ok
  exact (NativeBridgeBatch.reconciled auth.capture pass (assets tracked)).2.1 k

end SoraSwap.NativeBridgeSteps

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeSteps.extend,
      `SoraSwap.NativeBridgeSteps.Authentic.capture,
      `SoraSwap.NativeBridgeSteps.steady_iff,
      `SoraSwap.NativeBridgeSteps.noSkip,
      `SoraSwap.NativeBridgeSteps.accepted,
      `SoraSwap.NativeBridgeSteps.rollback,
      `SoraSwap.NativeBridgeSteps.assets,
      `SoraSwap.NativeBridgeSteps.collect,
      `SoraSwap.NativeBridgeSteps.verified,
      `SoraSwap.NativeBridgeSteps.reconciled] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"


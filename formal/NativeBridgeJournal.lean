/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeWindow
import SoraSwap.BridgeCheckpoint

/-! Pair the i-th release with the i-th local retirement. Other native
transitions change the native interval but do not advance this index. -/
namespace SoraSwap.NativeBridgeJournal
open Iroha Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation)
open BridgeRetirement (Book Permit Item)
open NativeBridgeSteps (Snapshot Tick Authentic Trace select finish review)
open NativeBridgeLink (Registry vault)
open NativeBridgeReserve (Receipt)
open BridgeCheckpoint (Position)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w v : Snapshot P} {s t : Book n} {ms : List (Mandate n)} {xs : List (Tick P n)}
  {i : Nat} {p : Permit n} {x : Item n}

def entries (w : Snapshot P) (ms : List (Mandate n)) (xs : List (Tick P n)) :=
  (ms.map Mandate.permit).zip ((select w xs).map Observation.item)

theorem localTrace (h : Trace b e v s w ms xs t) :
    BridgeRetirement.Trace b.localRoutes b.xor s (ms.map Mandate.permit)
      ((select w xs).map Observation.item) t := by
  induction h with
  | nil => exact .nil _
  | other _ _ ih => exact ih
  | paid one _ ih => exact .more one.localCall ih

theorem locate (h : Trace b e v s w ms xs t) (atPair : (entries w ms xs)[i]? = some (p,x)) :
    ∃ m o a z, ms[i]? = some m ∧ (select w xs)[i]? = some o ∧
      m.permit = p ∧ o.item = x ∧
      Position b.localRoutes b.xor s (ms.map Mandate.permit)
        ((select w xs).map Observation.item) i p x a z ∧ Receipt b e v a z m o := by
  induction h generalizing i with
  | nil => simp [entries] at atPair
  | other _ _ ih => exact ih atPair
  | @paid s mid last w u m ms y xs one tail ih =>
    cases i with
    | zero =>
      cases Option.some.inj atPair
      exact ⟨m,⟨w,u,y⟩,s,mid,rfl,rfl,rfl,rfl,⟨atPair,.nil _,one.localCall⟩,one⟩
    | succ i =>
      obtain ⟨d,o,a,z,dm,obs,pm,ox,pos,paid⟩ := ih (i := i) atPair
      exact ⟨d,o,a,z,dm,obs,pm,ox,⟨atPair,.more one.localCall pos.prior,pos.one⟩,paid⟩

/-- Any local witness at this ordinal, including the one verified
    against the keyed contract table, names the very same two books. -/
theorem indexed {a z : Book n} (auth : Authentic e w xs)
    (ok : review b e s w ms xs = (t,true))
    (pos : Position b.localRoutes b.xor s (ms.map Mandate.permit)
      ((select w xs).map Observation.item) i p x a z) :
    ∃ m o, ms[i]? = some m ∧ (select w xs)[i]? = some o ∧
      m.permit = p ∧ o.item = x ∧ Receipt b e (finish w xs) a z m o ∧
      Settlement.operation b.localRoutes x.call = none ∧
      o.later.ledger.amount (vault b p.key) + BridgeClaims.units p.payout =
        o.prior.ledger.amount (vault b p.key) ∧
      z.cash.locked p.key + BridgeClaims.units p.payout = a.cash.locked p.key := by
  obtain ⟨m,o,left,right,dm,obs,pm,ox,found,paid⟩ :=
    locate (NativeBridgeSteps.verified auth ok).1 pos.pair
  obtain ⟨rfl,rfl⟩ := pos.unique found
  refine ⟨m,o,dm,obs,pm,ox,paid,pos.one.noPacket,?_,pos.funds.2⟩
  have amount := (BridgeRetirement.assigned_iff.mp paid.localCall.matched).2.2.2.2.2.2.2.2.1
  have same := (BridgeRetirement.assigned_iff.mp paid.localCall.matched).1
  rw [← pm,same,← amount]
  exact paid.binding.loss

end SoraSwap.NativeBridgeJournal

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeJournal.localTrace,
      `SoraSwap.NativeBridgeJournal.locate,
      `SoraSwap.NativeBridgeJournal.indexed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"


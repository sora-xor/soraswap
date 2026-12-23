/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeSteps

/-! Exact reconciliation at every supplied step boundary. Changes outside
the release legs are counted separately for each native balance key.
A local reserve can share its vault with other tracked reserves. -/
namespace SoraSwap.NativeBridgeWindow
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation Evidence)
open BridgeRetirement (Book Item Permit Retired)
open BridgeClaims (units)
open NativeScale (Layout)
set_option Elab.async false
open NativeBridgeLink (Registry vault)
open NativeBridgeReserve (held Backed slack)
open NativeBridgeSteps (Snapshot Tick Authentic Trace finish select review)

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w u v : Snapshot P} {s t : Book n} {ms : List (Mandate n)}
  {xs : List (Tick P n)} {a : AssetKey}

def spent (e : Env P) (ms : List (Mandate n)) (a : AssetKey) :=
  (ms.map fun m => NativeBridgeCredits.debit e m a).sum

def received (e : Env P) (ms : List (Mandate n)) (a : AssetKey) :=
  (ms.map fun m => NativeBridgeCredits.credit e m a).sum

/-- Use *net* increases and decreases of each other transition.
    These totals make no claim about intermediate charges inside a step. -/
def incoming (a : AssetKey) : Snapshot P → List (Tick P n) → Nat
  | _,[] => 0
  | w,.other u :: xs => (u.ledger.amount a - w.ledger.amount a) + incoming a u xs
  | _,.paid _ u :: xs => incoming a u xs

def outgoing (a : AssetKey) : Snapshot P → List (Tick P n) → Nat
  | _,[] => 0
  | w,.other u :: xs => (w.ledger.amount a - u.ledger.amount a) + outgoing a u xs
  | _,.paid _ u :: xs => outgoing a u xs

theorem balances (h : Trace b e v s w ms xs t) (a : AssetKey) :
    (finish w xs).ledger.amount a + spent e ms a + outgoing a w xs =
      w.ledger.amount a + received e ms a + incoming a w xs := by
  induction h with
  | nil => simp [finish,spent,received,incoming,outgoing]
  | other _ _ ih => simp only [finish,incoming,outgoing]; omega
  | @paid s t z w u m ms x xs one _ ih =>
    have wallet : u.ledger.amount a + NativeBridgeCredits.debit e m a =
        w.ledger.amount a + NativeBridgeCredits.credit e m a := one.wallet a
    change (finish u xs).ledger.amount a + (NativeBridgeCredits.debit e m a + spent e ms a) +
      outgoing a u xs = w.ledger.amount a + (NativeBridgeCredits.credit e m a + received e ms a) +
      incoming a u xs
    omega

theorem obligations (h : Trace b e v s w ms xs t) (a : AssetKey) :
    held b t a + spent e ms a = held b s a := by
  induction h with
  | nil => rfl
  | other _ _ ih => exact ih
  | @paid s t z w u m ms x xs one _ ih =>
    change held b z a + (NativeBridgeCredits.debit e m a + spent e ms a) = _
    have part := one.reserves a
    omega

theorem noUnmatched {k : Nat} (h : Trace b e v s w ms xs t) (member : k ∈ b.keys) :
    outgoing (vault b k) w xs = 0 := by
  induction h with
  | nil => rfl
  | other gap _ ih =>
    rw [outgoing,ih,Nat.sub_eq_zero_of_le (NativeBridgeSteps.steady_iff.mp gap k member)]
  | paid _ _ ih => exact ih

theorem preserves (h : Trace b e v s w ms xs t) (safe : Backed b s w.ledger) :
    Backed b t (finish w xs).ledger ∧ ∀ k ∈ b.keys,
      slack b t (finish w xs).ledger (vault b k) = slack b s w.ledger (vault b k) +
        received e ms (vault b k) + incoming (vault b k) w xs := by
  have now (k : Nat) (mem : k ∈ b.keys) :
      held b t (vault b k) ≤ (finish w xs).ledger.amount (vault b k) ∧
      slack b t (finish w xs).ledger (vault b k) = slack b s w.ledger (vault b k) +
        received e ms (vault b k) + incoming (vault b k) w xs := by
    have ledger := balances h (vault b k)
    rw [noUnmatched h mem] at ledger
    have reserve := obligations h (vault b k)
    have before := safe (vault b k)
    unfold slack
    omega
  refine ⟨?_,fun k mem => (now k mem).2⟩
  intro a
  by_cases yes : ∃ k ∈ b.keys, a = vault b k
  · obtain ⟨k,mem,rfl⟩ := yes
    exact (now k mem).1
  · have absent : ∀ k ∈ b.keys, a ≠ vault b k := fun k mem eq => yes ⟨k,mem,eq⟩
    rw [held,NativeBridgeReserve.absent absent]
    exact Nat.zero_le _

theorem cut (h : Trace b e v s w ms xs t) (i : Nat) :
    ∃ pre post mid, ms = pre ++ post ∧ pre.length = (select w (xs.take i)).length ∧
      Trace b e v s w pre (xs.take i) mid ∧
      Trace b e v mid (finish w (xs.take i)) post (xs.drop i) t := by
  induction h generalizing i with
  | nil => exact ⟨[],[],_,rfl,by simp [select],by simp; exact .nil _ _,by simp [finish]; exact .nil _ _⟩
  | @other s t w u ms xs gap tail ih =>
    cases i with
    | zero => exact ⟨[],_,_,rfl,rfl,.nil _ _,.other gap tail⟩
    | succ i =>
      obtain ⟨pre,post,mid,eq,len,left,right⟩ := ih i
      exact ⟨pre,post,mid,eq,len,.other gap left,right⟩
  | @paid s t z w u m ms x xs one tail ih =>
    cases i with
    | zero => exact ⟨[],_,_,rfl,rfl,.nil _ _,.paid one tail⟩
    | succ i =>
      obtain ⟨pre,post,mid,eq,len,left,right⟩ := ih i
      exact ⟨m::pre,post,mid,congrArg (List.cons m) eq,congrArg Nat.succ len,.paid one left,right⟩

theorem prefixes (auth : Authentic e w xs) (ok : review b e s w ms xs = (t,true))
    (safe : Backed b s w.ledger) (i : Nat) :
    let first := xs.take i
    let count := (select w first).length
    let mid := finish w first
    ∃ z, Trace b e (finish w xs) s w (ms.take count) first z ∧
      Trace b e (finish w xs) z mid (ms.drop count) (xs.drop i) t ∧
      Backed b z mid.ledger ∧
      (∀ a, held b z a + spent e (ms.take count) a = held b s a) ∧
      ∀ k ∈ b.keys, let a := vault b k
                    mid.ledger.amount a + spent e (ms.take count) a =
                      w.ledger.amount a + received e (ms.take count) a + incoming a w first := by
  obtain ⟨pre,post,z,eq,len,left,right⟩ := cut (NativeBridgeSteps.verified auth ok).1 i
  dsimp only
  rw [eq,← len,List.take_left,List.drop_left]
  refine ⟨z,left,right,(preserves left safe).1,obligations left,?_⟩
  intro k mem
  simpa only [noUnmatched left mem,Nat.add_zero] using balances left (vault b k)

end SoraSwap.NativeBridgeWindow

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeWindow.balances,
      `SoraSwap.NativeBridgeWindow.obligations,
      `SoraSwap.NativeBridgeWindow.noUnmatched,
      `SoraSwap.NativeBridgeWindow.preserves,
      `SoraSwap.NativeBridgeWindow.cut,
      `SoraSwap.NativeBridgeWindow.prefixes] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"


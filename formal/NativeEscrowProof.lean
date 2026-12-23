/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEscrowLedger
import NativeCompactResult
import SoraSwap.SourceStatement

/-! Bind the ordinary handler exclusion to the posted operations, gross
wallet totals and every physical prefix of a checked signed record. -/
namespace SoraSwap.NativeEscrowProof
open Iroha (AccountId AssetKey LedgerEvent)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativeDisclosure (capture verifier)
open NativeOwnerRules (Encoding)
open NativeSlice (rows)
open NativeCompact (Record produce)
open NativeEscrowChain (Clear routes allowed)
open NativeEscrowLedger (Safe Fixed)
open NativeWallet (paid received volume)
open MultiSigner (Directory Step invocations ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open EffectAudit (Permits)
open AssetAccess (Entry)
open AssetPath (Rule)
open SourceStatement (actual)

variable {n : Nat} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
    {entries : List Entry} {table : List Rule} {m : Layout n} {w z : Store}
    {cs : List Call} {rs : List Row} {out : Record}

theorem noFlow {es : List LedgerEvent} {accounts : List AccountId} {k : AssetKey}
    (clean : ∀ e ∈ es, Clear accounts e) (mem : k.account ∈ accounts) :
    volume (paid k) es = 0 ∧ volume (received k) es = 0 := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e rest ih =>
    have now := clean e List.mem_cons_self
    have later := ih fun x h => clean x (List.mem_cons_of_mem _ h)
    simp only [volume,List.map_cons,List.sum_cons] at later ⊢
    rw [later.1,later.2,Nat.add_zero,Nat.add_zero]
    cases e with
    | move a b q =>
      have first : k ≠ a := fun eq => now.1 (eq ▸ mem)
      have last : k ≠ b := fun eq => now.2 (eq ▸ mem)
      simp [paid,received,first,last]
    | mint a q | burn a q =>
      have diff : k ≠ a := fun eq => now (eq ▸ mem)
      simp [paid,received,diff]
    | define => exact ⟨rfl,rfl⟩
    | _ => contradiction

def Unchanged (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n) (w : Store) :=
  ∀ a i, (m.key a i).account ∈ routes w →
    actual s xs i a = ⟨0,0⟩ ∧ (ledger s xs).balance a i = s.balance a i

theorem balances (clean : ∀ e ∈ NativeRealization.expected m s xs, Clear (routes w) e) :
    Unchanged s xs m w := by
  intro a i listed
  have none := noFlow clean listed
  unfold NativeRealization.expected at none
  obtain ⟨first,last⟩ := NativeWallet.volumes m (AssetHistory.journal s (invocations xs)) a i
  rw [first,last] at none
  have gross : actual s xs i a = ⟨0,0⟩ := by
    simp only [actual,none.1,none.2]
  have eq := SourceStatement.equation s xs i a
  rw [gross] at eq
  exact ⟨gross,eq⟩

structure Result (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n)
    (w z : Store) (cs : List Call) (out : Record) : Prop where
  same : routes z = routes w
  commands : cs.all (allowed (routes w)) = true
  signed : ∀ e ∈ NativeRealization.expected m s xs, Clear (routes w) e
  wallets : Unchanged s xs m w
  physical : Safe (routes w) (trace (rows out.groups))
  full : ∀ k : AssetKey, k.account ∈ routes w →
    Fixed k w.numeric.ledger (trace (rows out.groups)) z.numeric.ledger
  cuts : ∀ left right, trace (rows out.groups) = left ++ right →
    ∃ mid, Iroha.replay left w.numeric.ledger = .ok mid ∧
      Iroha.replay right mid = .ok z.numeric.ledger ∧
      ∀ k : AssetKey, k.account ∈ routes w →
        Fixed k w.numeric.ledger left mid ∧ Fixed k mid right z.numeric.ledger

def Checked (entries : List Entry) (table : List Rule) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store) (out : Record),
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    produce table (AssetPath.internal table s (invocations xs)) (verifier p) users allow
      chain enc protect m (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    NativePhysical.Report entries users s xs allow chain enc protect m w cs rs z ∧
      Result s xs m w z cs out

theorem verified (base : NativeCompact.Checked entries table) : Checked entries table := by
  intro n p users s xs allow chain enc protect m w cs rs z out start safe budget exec made
  obtain ⟨_,same,_,report,_⟩ := base users s xs allow chain enc protect m w cs rs z out
    start safe budget exec made
  obtain ⟨kept,permitted,_⟩ := NativeEscrowChain.chain exec
  have good := NativeEscrowLedger.physical report
  have clean : ∀ e ∈ NativeRealization.expected m s xs, Clear (routes w) e := by
    rw [← report.order]
    exact good
  have traceOk := exec.history.segmented.replayed
  refine ⟨report,kept,permitted,clean,balances clean,?_,?_,?_⟩
  · rw [same]; exact good
  · rw [same]; exact fun _ listed => NativeEscrowLedger.fixed traceOk good listed
  · rw [same]; exact fun _ _ cut => NativeEscrowLedger.split traceOk good cut

end SoraSwap.NativeEscrowProof


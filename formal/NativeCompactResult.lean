/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCompact

/-! Exact information released by a decision and local reconstruction. -/
namespace SoraSwap.NativeCompact

open Iroha (AccountId LedgerEvent replay)
open NativeEffects (principal trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeDisclosure (Verification Receipt capture verifier)
open NativeOwnerRules (Encoding)
open NativeSlice (rows)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open EffectAudit (Permits)
open AssetAccess (Entry)
open AssetPath (Rule Certified)

variable {n : Nat} {table : List Rule} {cfg : Verification} {users : Directory}
  {allow : Permits n} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {x : Receipt n} {out : Record} {host : Bool}

theorem refused :
    produce table host cfg users allow chain enc protect m x = none ↔
      (host && NativePath.audit table cfg users allow chain enc protect m x) = false := by
  rw [← decision,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none]

/-- Allow different signer populations, layouts, admission policies and
    even different numbers of accounts. The result reveals the verdict
    and, only on acceptance, these three projections. -/
theorem disclosure {n' : Nat} {table' : List Rule} {host' : Bool} {cfg' : Verification}
    {users' : Directory} {allow' : Permits n'} {chain' : UInt16} {enc' : Encoding}
    {protect' : AccountId → Bool} {m' : Layout n'} {y : Receipt n'} :
    produce table host cfg users allow chain enc protect m x =
      produce table' host' cfg' users' allow' chain' enc' protect' m' y ↔
    let left := host && NativePath.audit table cfg users allow chain enc protect m x
    let right := host' && NativePath.audit table' cfg' users' allow' chain' enc' protect' m' y
    left = right ∧ (left = true → physical x = physical y ∧ calls m x = calls m' y ∧
      x.opening = y.opening) := by
  dsimp only
  constructor
  · intro same
    have eq := congrArg Option.isSome same
    rw [decision,decision] at eq
    refine ⟨eq,fun ok => ?_⟩
    have made := accepted.mpr ⟨Bool.and_eq_true_iff.mp ok,rfl⟩
    obtain ⟨_,rx,ox,sx⟩ := contents made
    rw [same] at made
    obtain ⟨_,ry,oy,sy⟩ := contents made
    exact ⟨rx.symm.trans ry,ox.symm.trans oy,sx.symm.trans sy⟩
  · rintro ⟨eq,obs⟩
    cases h : host && NativePath.audit table cfg users allow chain enc protect m x with
    | false => exact (refused.mpr h).trans (refused.mpr (eq.symm.trans h)).symm
    | true =>
      have equal : group m x = group m' y := by
        obtain ⟨r,o,s⟩ := obs h
        rw [group,group,r,o,s]
      exact (accepted.mpr ⟨Bool.and_eq_true_iff.mp h,equal⟩).trans
        (accepted.mpr ⟨Bool.and_eq_true_iff.mp (eq.symm.trans h),rfl⟩).symm

/-- The full initial ledger stays with the host so that unrelated stored
    rows can be preserved. No signing or permit inputs enter reconstruction. -/
def reconstruct (l : Iroha.Ledger) (out : Record) : Except Iroha.Err Iroha.Ledger :=
  let es := trace (rows out.groups)
  match replay (principal (rows out.groups)) (NativeAdmissions.prepared l es) with
  | .error e => .error e
  | .ok f => .ok (NativeStorage.restore l f es)

theorem stored (l : Iroha.Ledger)
    (ok : produce table host cfg users allow chain enc protect m x = some out) :
    reconstruct l out = NativeStorage.reconstruct cfg allow chain enc protect m l x := by
  obtain ⟨_,r,o,_⟩ := contents ok
  have permit : NativeInput.replay cfg.sha cfg.fields users x.notices
      (NativeDisclosure.restrict cfg chain enc protect m allow) = true := by
    rw [produce] at ok
    split at ok
    · rename_i h
      simp only [screen,Bool.and_eq_true] at h
      exact h.2.1.2
    · contradiction
  dsimp only [reconstruct,NativeStorage.reconstruct]
  rw [permit_events (cfg := cfg) permit,← o,NativeSlice.agreement,r]
  rfl

def Checked (entries : List Entry) (table : List Rule) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store) (out : Record),
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    produce table (AssetPath.internal table s (invocations xs)) (verifier p) users allow
      chain enc protect m (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    inspect table out = true ∧ rows out.groups = segments rs ∧
    reconstruct w.numeric.ledger out = .ok z.numeric.ledger ∧
    NativePhysical.Report entries users s xs allow chain enc protect m w cs rs z ∧
    ∀ pre e post, trace (rows out.groups) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧ NativePath.Source table s xs allow m pre e post

theorem verified {entries : List Entry} (approved : AssetAccess.approved entries)
    (cert : Certified entries table) : Checked entries table := by
  intro n p users s xs allow chain enc protect m w cs rs z out start safe budget exec made
  obtain ⟨⟨internal,pass⟩,_⟩ := accepted.mp made
  obtain ⟨report,storage,_,each⟩ := NativePath.verified approved cert users s xs allow chain enc
    protect m w cs rs z start safe budget exec internal pass
  obtain ⟨check,r,_⟩ := contents made
  have same : rows out.groups = segments rs := by
    rw [r,physical,capture]
    simp only [List.map_map]
    rfl
  exact ⟨check,same,(stored _ made).trans storage,report,
    fun pre e post eq => each pre e post (by rw [← same]; exact eq)⟩

end SoraSwap.NativeCompact

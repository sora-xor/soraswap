/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStored
import NativePhysical

/-!
An absent balance and a stored zero agree on the amount. Reconstruct
the exact optional entries as well as account existence on the local
ledger. The opening ledger stays local, outside the reduced audit.
-/
namespace SoraSwap.NativeStorage

open Iroha (AccountId AssetKey LedgerEvent replay)
open NativeEffects (Segment trace)
open NativePosting (full mark extras selected)
open NativeStored (cell flag existence)
open NativeAdmissions (prepared)
open NativeHandlerSegments (Segmented)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeDisclosure (Verification Receipt capture verifier)
open NativeOwnerRules (Encoding)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open EffectAudit (Permits)
open AssetAccess (Entry)

variable {l f v : Iroha.Ledger} {es : List LedgerEvent} {rows : List Segment}

theorem no_removal (run : Segmented l rows v) (a : AccountId) :
    LedgerEvent.account a false ∉ trace rows := by
  rw [← NativePosting.full_mark]
  intro mem
  obtain ⟨⟨b,e⟩,seen,eq⟩ := List.mem_map.mp mem
  change e = .account a false at eq
  subst e
  cases b with
  | false =>
    have h := NativeAuxiliary.fenced run (.account a false)
      (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨seen,rfl⟩,rfl⟩)
    contradiction
  | true =>
    have h := (NativeRealization.accounting run).kind (.account a false)
      (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨seen,rfl⟩,rfl⟩)
    contradiction

private theorem present (a : AccountId) (old : Bool) (none : LedgerEvent.account a false ∉ es) :
    es.foldl (existence a) old = (old || decide (LedgerEvent.account a true ∈ es)) := by
  induction es generalizing old with
  | nil => simp
  | cons e es ih =>
    have rest : LedgerEvent.account a false ∉ es := fun mem => none (.tail _ mem)
    rw [List.foldl_cons,ih _ rest]
    cases e <;> try simp [existence]
    case account b state =>
      by_cases same : a = b
      · subst b
        cases state
        · exact (none (.head _)).elim
        · simp
      · simp [same]

theorem accounts (run : Segmented l rows v) :
    v.account = (prepared l (trace rows)).account := by
  funext a
  rw [NativeStored.account run.replayed, present _ _ (no_removal run a)]
  rfl

/-- A discarded event can change presence only at a key on a
    zero-quantity movement, mint or burn. -/
def ZeroAt (k : AssetKey) : LedgerEvent → Prop
  | .move src dst q => q = 0 ∧ (k = src ∨ k = dst)
  | .mint dst q => q = 0 ∧ k = dst
  | .burn src q => q = 0 ∧ k = src
  | _ => False

theorem filtered (k : AssetKey) (old : Bool) (none : ∀ e ∈ es, ¬ ZeroAt k e) :
    es.foldl (flag k) old = (es.filter relevant).foldl (flag k) old := by
  induction es generalizing old with
  | nil => rfl
  | cons e es ih =>
    have first := none e (.head _)
    have rest : ∀ y ∈ es, ¬ ZeroAt k y := fun y mem => none y (.tail _ mem)
    rw [List.foldl_cons,List.filter_cons]
    split
    · exact ih _ rest
    · rename_i dropped
      have unchanged : flag k old e = old := by
        cases e <;> simp [relevant] at dropped <;> simp [ZeroAt,dropped] at first
        all_goals simp_all [flag]
      rw [unchanged,ih _ rest]

theorem difference (physical : replay es l = .ok v)
    (principal : replay (es.filter relevant) (prepared l es) = .ok f)
    (k : AssetKey) (same : v.amount k = f.amount k) (diff : v.bal k ≠ f.bal k) :
    v.amount k = 0 ∧ f.amount k = 0 ∧ ∃ e ∈ es, ZeroAt k e := by
  rw [NativeStored.balance physical,NativeStored.balance principal,same] at diff
  have empty : f.amount k = 0 := by
    apply Classical.byContradiction
    intro pos
    simp [cell,pos] at diff
  refine ⟨same.trans empty,empty,?_⟩
  apply Classical.byContradiction
  intro none
  rw [filtered k _ (fun e mem atKey => none ⟨e,mem,atKey⟩)] at diff
  exact diff rfl

/-- Only the final zero-entry flags need correction after replaying
    the authorized principal journal from the prepared account table. -/
def restore (l f : Iroha.Ledger) (es : List LedgerEvent) : Iroha.Ledger :=
  {f with bal := fun k => cell (f.amount k) (es.foldl (flag k) (l.bal k).isSome)}

theorem rebuild (run : Segmented l rows v) (amounts : ∀ k, v.amount k = f.amount k)
    (supply : v.supply = f.supply) (spec : v.spec = f.spec)
    (admitted : f.account = (prepared l (trace rows)).account) :
    restore l f (trace rows) = v := by
  have bal : (restore l f (trace rows)).bal = v.bal := by
    funext k
    rw [NativeStored.balance run.replayed,amounts]
    rfl
  have same := admitted.trans (accounts run).symm
  cases f
  cases v
  simp only [restore] at bal ⊢
  cases supply
  cases spec
  cases same
  cases bal
  rfl


variable {n : Nat} {p : Population} {entries : List Entry}

def reconstruct (cfg : Verification) (allow : Permits n) (chain : UInt16)
    (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (l : Iroha.Ledger) (receipt : Receipt n) : Except Iroha.Err Iroha.Ledger :=
  let es := trace (receipt.postings.map NativeDisclosure.Posting.segment)
  let permitted := NativeDisclosure.restrict cfg chain enc protect m allow
  let events := NativeScale.events m (NativeInput.journal permitted receipt.notices)
  match replay events (prepared l es) with
  | .error e => .error e
  | .ok f => .ok (restore l f es)

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store),
    AssetTrace.Mapped entries (invocations xs) → Matches m s w.numeric.ledger →
    LedgerScale.Safe m.scale s → LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    let receipt := capture s (inputs xs) protect w.numeric.ledger rs cs
    NativeDisclosure.audit (verifier p) users allow chain enc protect m receipt = true →
    let es := trace (segments rs)
    reconstruct (verifier p) allow chain enc protect m w.numeric.ledger receipt = .ok z.numeric.ledger ∧
    ∃ f, replay (es.filter relevant) (prepared w.numeric.ledger es) = .ok f ∧
      NativeExact.Exact m s xs w.numeric.ledger f (segments rs) z.numeric.ledger ∧
      z.numeric.ledger.account = f.account ∧
      ∀ k, z.numeric.ledger.bal k ≠ f.bal k →
        z.numeric.ledger.amount k = 0 ∧ f.amount k = 0 ∧ ∃ e ∈ es, ZeroAt k e

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s xs allow chain enc protect m w cs rs z mapped start safe room exec
  dsimp only
  intro pass
  rw [NativeDisclosure.equivalent] at pass
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).2
  obtain ⟨f,report,exactPaid⟩ := NativeExact.verified approved users s xs allow chain enc protect m
    w.numeric.ledger (segments rs) z.numeric.ledger mapped start safe room exec.history.segmented ok
  have receipt := report.signed.permits.receipt
  have same := rebuild report.native exactPaid.amounts exactPaid.supplies exactPaid.specs receipt.accounts
  have order := (NativePhysical.physical exec report).order
  have principal : replay ((trace (segments rs)).filter relevant)
      (prepared w.numeric.ledger (trace (segments rs))) = .ok f := by
    rw [order]
    exact receipt.replay
  refine ⟨?_,f,principal,exactPaid,(accounts report.native).trans receipt.accounts.symm,
    fun k => difference report.native.replayed principal k (exactPaid.amounts k)⟩
  have kept : (rs.map (NativeDisclosure.hide protect)).map NativeDisclosure.Posting.segment =
      segments rs := by rw [List.map_map]; rfl
  simp only [reconstruct,capture,kept,NativeDisclosure.restriction,NativeInput.journal_eq,
    report.signed.permits.authorized,same]

end SoraSwap.NativeStorage

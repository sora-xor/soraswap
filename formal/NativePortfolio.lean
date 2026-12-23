/- SPDX-License-Identifier: Apache-2.0 -/
import NativeLabelIssuer

/-!
Apply several wallet limits to the same packet history. Each wallet
uses the same approvals and request list, but chooses its own allowance
function and maximum. Screen the extra policies without repeating the
common replay, rebuilding the issuer or creating new labels.
-/
namespace SoraSwap.NativePortfolio

open NativeSeries (Settings Packet review audit capacity collect)
open NativeCompact (Record)
open AssetPath (Rule)
open SharedSeries (Wallet)
open Iroha (AssetKey)

structure Plan (n : Nat) where
  wallet : Wallet n
  maximum : Nat

variable {n : Nat} {table : List Rule} {fs : List AssetBinding.Function}
  {d : Settings n} {a b : Plan n} {ps : List (Packet n)} {os : List Record}

def select (d : Settings n) (a : Plan n) := { d with wallet := a.wallet }

def key (d : Settings n) (a : Plan n) : AssetKey :=
  d.layout.key a.wallet.asset a.wallet.account

def allow (d : Settings n) (x : Packet n) :=
  let policy := d.policy x.requests
  x.localData.any (NativeSharedWallet.screen d.encoding d.protect d.layout policy) &&
    x.localData.any (fun y => NativeShared.projected d.pad x.network x.resolve y policy)

def replay (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (x : Packet n) :=
  NativeShared.replay table fs x.host x.network x.resolve (NativeFinite.path x.sites)
    x.window d.chain d.encoding d.protect d.layout d.venue d.hub d.pad x.localData

def fits (d : Settings n) (ps : List (Packet n)) (a : Plan n) :=
  decide (capacity (select d a) ps ≤ a.maximum) && ps.all (allow (select d a))

def common (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (ps : List (Packet n)) :=
  if SharedStream.check (collect ps) then ps.mapM (replay table fs d) else none

theorem review_eq (x : Packet n) :
    review table fs (select d a) x =
      if allow (select d a) x then replay table fs d x else none := by
  simp only [review,select,allow,replay,NativeSharedWallet.review,NativeShared.enforce,
    List.all_cons,List.all_nil,Bool.and_true]
  split <;> simp_all

theorem many :
    ps.mapM (review table fs (select d a)) =
      if ps.all (allow (select d a)) then ps.mapM (replay table fs d) else none := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,review_eq,ih,List.all_cons]
    cases allow (select d a) x <;> cases xs.all (allow (select d a)) <;>
      cases replay table fs d x <;> rfl

theorem audit_eq : audit table fs (select d a) a.maximum ps =
    if fits d ps a then common table fs d ps else none := by
  rw [audit,many,common,fits]
  cases SharedStream.check (collect ps) <;> cases decide (capacity (select d a) ps ≤ a.maximum) <;>
    cases ps.all (allow (select d a)) <;> rfl

def one (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (a : Plan n) (ps : List (Packet n)) :=
  NativeLabelIssuer.run table fs (select d a) a.maximum ps

theorem one_iff :
    one table fs d a ps = some (NativeLabelIssuer.view (select d a) ps,os) ↔
      fits d ps a = true ∧ common table fs d ps = some os := by
  rw [one,NativeLabelIssuer.run_eq,audit_eq]
  cases h : fits d ps a <;> cases common table fs d ps <;> simp

theorem same_labels :
    (NativeLabelIssuer.view (select d a) ps).signatures =
      (NativeLabelIssuer.view (select d b) ps).signatures ∧
    (NativeLabelIssuer.view (select d a) ps).identifiers =
      (NativeLabelIssuer.view (select d b) ps).identifiers ∧
    (NativeLabelIssuer.view (select d a) ps).reserved = capacity (select d a) ps :=
  ⟨rfl,rfl,rfl⟩

def check (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (plans : List (Plan n)) (ps : List (Packet n)) : Option (List Record) :=
  match plans with
  | [] => none
  | a :: rest => if rest.all (fits d ps) then (one table fs d a ps).map Prod.snd else none

theorem check_iff {plans : List (Plan n)} :
    check table fs d plans ps = some os ↔ plans ≠ [] ∧
      ∀ a ∈ plans, one table fs d a ps = some (NativeLabelIssuer.view (select d a) ps,os) := by
  cases plans with
  | nil => simp [check]
  | cons a rest =>
    simp only [check,one_iff,List.forall_mem_cons,List.cons_ne_nil,ne_eq,not_false_eq_true,true_and]
    have yes : (one table fs d a ps).map Prod.snd = some os ↔
        fits d ps a = true ∧ common table fs d ps = some os := by
      rw [← one_iff,one,NativeLabelIssuer.run_eq]
      cases audit table fs (select d a) a.maximum ps <;> simp
    split
    · rename_i ok
      rw [yes]
      exact ⟨fun h => ⟨h,fun _ mem => ⟨List.all_eq_true.mp ok _ mem,h.2⟩⟩,And.left⟩
    · rename_i bad
      exact ⟨(fun h => nomatch h),fun h => (bad (List.all_eq_true.mpr fun _ mem =>
        (h.2 _ mem).1)).elim⟩

theorem reordered {first second : List (Plan n)} (same : ∀ a, a ∈ first ↔ a ∈ second) :
    check table fs d first ps = check table fs d second ps := by
  have iff (xs ys : List (Plan n)) (eq : ∀ a, a ∈ xs ↔ a ∈ ys) (out : List Record)
      (ok : check table fs d xs ps = some out) : check table fs d ys ps = some out := by
    obtain ⟨nonempty,all⟩ := check_iff.mp ok
    refine check_iff.mpr ⟨?_,fun a mem => all a ((eq a).mpr mem)⟩
    obtain ⟨a,h⟩ := List.exists_mem_of_ne_nil xs nonempty
    exact List.ne_nil_of_mem ((eq a).mp h)
  cases h : check table fs d first ps with
  | some out => exact (iff _ _ same out h).symm
  | none =>
    cases j : check table fs d second ps with
    | none => rfl
    | some out => exact h.symm.trans (iff _ _ (fun a => (same a).symm) out j)

/-- Settings do not change the execution when only the selected wallet changes. -/
theorem packet_eq {p : SignerTimeline.Population} (bs : List (NativeSeries.Block p n))
    (d : Settings n) (a : Plan n) (s : Ledger.State n) (w : NativeProgram.Store) :
    NativeSeries.packets table (select d a) s w bs = NativeSeries.packets table d s w bs := by
  induction bs generalizing s w with
  | nil => rfl
  | cons b bs ih =>
    rw [NativeSeries.packets,NativeSeries.packets,ih]
    rfl

theorem runs {p : SignerTimeline.Population} {bs : List (NativeSeries.Block p n)}
    {s : Ledger.State n} {w z : NativeProgram.Store} (a : Plan n)
    (h : NativeSeries.Runs d s w bs z) : NativeSeries.Runs (select d a) s w bs z := by
  induction h with
  | nil => exact .nil ..
  | cons one _ ih => exact .cons ⟨one.initial,one.budget,one.execution⟩ ih

theorem all_reports {entries : List AssetAccess.Entry}
    (full : NativeLabelIssuer.Checked entries table fs)
    {p : SignerTimeline.Population} {bs : List (NativeSeries.Block p n)}
    {s : Ledger.State n} {w z : NativeProgram.Store} {plans : List (Plan n)}
    (directory : SharedSafety.Coherent (MultiSigner.events (NativeSeries.steps bs))) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (safe : LedgerScale.Safe d.layout.scale s)
    (observed : NativeSeries.Runs d s w bs z)
    (ok : check table fs d plans (NativeSeries.packets table d s w bs) = some os) :
    ∀ a ∈ plans, NativeSeriesProof.Report entries table fs (select d a) s w bs z os a.maximum := by
  intro a mem
  have success := (check_iff.mp ok).2 a mem
  rw [one,← packet_eq bs d a s w] at success
  exact (full (select d a) s w bs z os a.maximum _ directory codec initial safe
    (runs a observed) success).2.2.2

end SoraSwap.NativePortfolio

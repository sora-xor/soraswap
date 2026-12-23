/- SPDX-License-Identifier: Apache-2.0 -/
import NativePortfolio
import NativeDebitCover

/-!
Tie every protected principal debit to a unique wallet limit. Sum
capacities only within one native asset definition. The protection
policy, layout, prior settings and history are trusted inputs.
-/
namespace SoraSwap.NativePortfolioProof

open NativePortfolio (Plan key select check one)
open NativeDebitCover (covered source gross keysFor)
open NativeSeries (Settings Packet Block packets Runs requests)
open NativeSeriesProof (records)
open NativeCompact (Record)
open NativeWallet (paid volume)
open NativeProgram (Store)
open NativeEffects (trace)
open AssetPath (Rule)
open AssetAccess (Entry)
open Iroha (AssetKey AssetDefId LedgerEvent)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {entries : List Entry}
  {table : List Rule} {fs : List AssetBinding.Function}
  {d : Settings n} {plans : List (Plan n)} {ps : List (Packet n)} {os : List Record}
  {s : Ledger.State n} {w z : Store} {bs : List (Block p n)}

def events (os : List Record) := trace (records os)

def run (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (plans : List (Plan n)) (ps : List (Packet n)) :=
  (check table fs d plans ps).filter fun out => covered d.protect (plans.map (key d)) (events out)

theorem run_iff :
    run table fs d plans ps = some os ↔ plans ≠ [] ∧
      (∀ a ∈ plans, one table fs d a ps = some (NativeLabelIssuer.view (select d a) ps,os)) ∧
      covered d.protect (plans.map (key d)) (events os) = true := by
  rw [run,Option.filter_eq_some_iff,NativePortfolio.check_iff,and_assoc]

theorem ordered {other : List (Plan n)} (same : plans.Perm other) :
    run table fs d plans ps = run table fs d other ps := by
  have cc : ∀ es, covered d.protect (plans.map (key d)) es =
      covered d.protect (other.map (key d)) es := by
    intro es
    have perm := same.map (key d)
    rw [Bool.eq_iff_iff,NativeDebitCover.covered_iff,NativeDebitCover.covered_iff]
    simp only [perm.nodup_iff,perm.mem_iff]
  rw [run,run,NativePortfolio.reordered (fun _ => same.mem_iff)]
  exact congrArg (fun pred => (check table fs d other ps).filter pred) (funext fun os => cc (events os))

theorem injective {a b : Plan n} (distinct : (plans.map (key d)).Nodup)
    (left : a ∈ plans) (right : b ∈ plans) (eq : key d a = key d b) : a = b := by
  induction plans with
  | nil => cases left
  | cons c rest ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (distinct.1 (List.mem_map.mpr ⟨b,r,eq.symm⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨a,l,eq⟩)).elim
    · exact ih distinct.2 l r

theorem assigned {e : LedgerEvent} {k : AssetKey}
    (ok : covered d.protect (plans.map (key d)) (events os) = true)
    (seen : e ∈ events os) (src : source e = some k) (protectedAccount : d.protect k.account = true) :
    ∃ a ∈ plans, key d a = k ∧ ∀ b ∈ plans, key d b = k → b = a := by
  obtain ⟨a,listed,hit⟩ := List.mem_map.mp (NativeDebitCover.included ok seen src protectedAccount)
  exact ⟨a,listed,hit,fun _ mem h => injective (NativeDebitCover.covered_iff.mp ok).1 mem listed
    (h.trans hit.symm)⟩

def group (d : Settings n) (asset : AssetDefId) (plans : List (Plan n)) :=
  plans.filter fun a => decide ((key d a).definition = asset)

def reserve (bs : List (Block p n)) (a : Plan n) :=
  SharedBudget.cap (requests bs) a.wallet.amount

theorem selected (d : Settings n) (asset : AssetDefId) (plans : List (Plan n)) :
    keysFor asset (plans.map (key d)) = (group d asset plans).map (key d) := by
  induction plans with
  | nil => rfl
  | cons a rest ih =>
    unfold group keysFor at *
    simp only [List.map_cons,List.filter_cons,ih]
    split <;> rfl

theorem add_bounds {α : Type} (xs : List α) {f g : α → Nat}
    (each : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (each _ List.mem_cons_self)
      (ih (fun _ h => each _ (List.mem_cons_of_mem _ h)))

def Bounded (d : Settings n) (plans : List (Plan n)) (bs : List (Block p n))
    (os : List Record) :=
  ∀ asset pre post, events os = pre ++ post →
    let chosen := group d asset plans
    let total := volume (gross d.protect asset) pre
    total = (chosen.map fun a => volume (paid (key d a)) pre).sum ∧
    total ≤ (chosen.map (reserve bs)).sum ∧
    (chosen.map (reserve bs)).sum ≤ (chosen.map Plan.maximum).sum

theorem bounded (ok : covered d.protect (plans.map (key d)) (events os) = true)
    (reports : ∀ a ∈ plans, NativeSeriesProof.Report entries table fs (select d a) s w bs z os a.maximum) :
    Bounded d plans bs os := by
  intro asset pre post cut
  have eq := NativeDebitCover.exact_prefix ok asset cut
  rw [selected,List.map_map] at eq
  have inside : group d asset plans ⊆ plans := fun _ h => (List.mem_filter.mp h).1
  refine ⟨eq,?_,add_bounds _ fun a mem => (reports a (inside mem)).payments.2.2.1⟩
  rw [eq]
  exact add_bounds _ fun a mem => (reports a (inside mem)).payments.2.2.2.1 pre post cut

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) : Prop where
  nonempty : plans ≠ []
  each : ∀ a ∈ plans, NativeSeriesProof.Report entries table fs (select d a) s w bs z os a.maximum
  coverage : covered d.protect (plans.map (key d)) (events os) = true
  unique : ∀ e ∈ events os, ∀ k, source e = some k → d.protect k.account = true →
    ∃ a ∈ plans, key d a = k ∧ ∀ b ∈ plans, key d b = k → b = a
  totals : Bounded d plans bs os

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record),
    SharedSafety.Coherent (MultiSigner.events (NativeSeries.steps bs)) → (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    run table fs d plans (packets table d s w bs) = some os →
    Report entries table fs d plans s w bs z os

theorem verified (full : NativeLabelIssuer.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os directory codec initial safe observed ok
  obtain ⟨nonempty,all,coverage⟩ := run_iff.mp ok
  have reports := NativePortfolio.all_reports full directory codec initial safe observed
    (NativePortfolio.check_iff.mpr ⟨nonempty,all⟩)
  exact ⟨nonempty,reports,coverage,fun _ hit _ => assigned coverage hit,bounded coverage reports⟩

end SoraSwap.NativePortfolioProof

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletCoverage

/-!
Reconcile all enrolled statements at one physical cut, separately for
each asset definition. Count a self-transfer once as a gross debit. The
cut supplies a local row count per key. A final total needs only the
ordered list of checked statements for that asset.
-/
namespace SoraSwap.NativeWalletTotals
open NativeSeries (Settings Block)
open NativeProgram (Store)
open NativePortfolio (Plan key)
open NativeCompact (Record)
open NativePortfolioProof (events group reserve)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (AssetDefId LedgerEvent)
open NativeWallet (paid volume)
open NativeDebitCover (gross)
open NativeWalletMovements (project delta)
open NativeWalletSelection (Target target)
open NativeWalletStatement (release)
open NativeWalletCoverage (Report)
open FundingPlan (Flow Prefixes)
open WalletRows (answer)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {pre post : List LedgerEvent} {asset : AssetDefId} {g : Nat}

abbrev Statements := Target → Option (List Flow)

/-- The row counts can differ across wallets at the same physical cut. -/
def reading (d : Settings n) (out : Statements) (pre : List LedgerEvent)
    (q : Plan n → Nat) (b : Plan n) :=
  answer (out (target d b)) (q b) (project (key d b) pre).length

/-- Failure of any reading withholds the sum. -/
def tally (d : Settings n) (plans : List (Plan n)) (asset : AssetDefId)
    (out : Statements) (pre : List LedgerEvent) (q : Plan n → Nat) :=
  ((group d asset plans).mapM (fun b => (reading d out pre q b).map Prod.snd)).map List.sum

private theorem permute {α : Type} (f : α → Option Nat) {xs ys : List α}
    (perm : xs.Perm ys) :
    (xs.mapM f).map List.sum = (ys.mapM f).map List.sum := by
  have step (a : α) (zs : List α) : ((a :: zs).mapM f).map List.sum =
      (f a).bind (fun x => ((zs.mapM f).map List.sum).map (x + ·)) := by
    rw [List.mapM_cons]
    cases f a <;> cases zs.mapM f <;> rfl
  induction perm with
  | nil => rfl
  | cons b _ ih => rw [step,step,ih]
  | swap b c rest =>
    rw [step,step b rest,step b,step c rest]
    cases f b <;> cases f c <;> cases (rest.mapM f).map List.sum <;> simp [Nat.add_left_comm]
  | trans _ _ first second => exact first.trans second

theorem ordered {other : List (Plan n)} (perm : plans.Perm other) (q : Plan n → Nat) :
    tally d plans asset (release table fs d plans s w bs xs a) pre q =
      tally d other asset (release table fs d other s w bs xs a) pre q := by
  have same : release table fs d plans s w bs xs a = release table fs d other s w bs xs a :=
    funext fun _ => NativeWalletStatement.ordered perm
  rw [same]
  exact permute _ (perm.filter _)

private theorem gather {α : Type} (as : List α) (read : α → Option Nat)
    (ok : α → Prop) (value : α → Nat)
    (each : ∀ b ∈ as, ∀ j, read b = some j ↔ ok b ∧ j = value b) :
    (as.mapM read).map List.sum = some g ↔
      (∀ b ∈ as, ok b) ∧ g = (as.map value).sum := by
  have full (xs : List Nat) : as.mapM read = some xs ↔
      (∀ b ∈ as, ok b) ∧ xs = as.map value := by
    induction as generalizing xs with
    | nil => simp [eq_comm]
    | cons b rest ih =>
      have next := ih (fun _ h => each _ (List.mem_cons_of_mem _ h))
      simp [List.mapM_cons,Option.bind_eq_some_iff,each b List.mem_cons_self,next,and_assoc]
      exact fun _ _ => eq_comm
  simp [Option.map_eq_some_iff,full,and_assoc,eq_comm]

/-- For arbitrary opening amounts, the sum exists exactly when every
    chosen plan can fund its own prefix. Its value is independent of them. -/
theorem tally_iff (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ []) (split : events os = pre ++ post) (q : Plan n → Nat) :
    tally d plans asset (release table fs d plans s w bs xs a) pre q = some g ↔
      (∀ b ∈ group d asset plans, Prefixes (delta (key d b)) (q b) pre) ∧
        g = volume (gross d.protect asset) pre := by
  have portfolio := report.signed.requests.payment.signed.payment.signed.payment.history.credentials.portfolio
  rw [(portfolio.totals asset pre post split).1]
  apply gather
  intro b mem j
  have one := report.all active b (List.mem_filter.mp mem).1
  rw [reading,one.output,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨x,y⟩,hit,rfl⟩
    obtain ⟨funded,_,cost⟩ := (NativeWalletCuts.answers split).mp hit
    exact ⟨funded,cost⟩
  · rintro ⟨funded,rfl⟩
    have net := FundingPlan.equation (FundingPlan.prefixes.mpr funded)
    exact ⟨(_,_),(NativeWalletCuts.answers split).mpr ⟨funded,net,rfl⟩,rfl⟩

def actual (d : Settings n) (w : Store) (b : Plan n) := w.numeric.ledger.amount (key d b)

/-- The readings are simultaneous. Every plan sees the same replay cut,
    even when some plans have no movements in the prefix. -/
theorem simultaneous (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ []) (split : events os = pre ++ post) :
    ∃ u l, NativeOperationStates.AtCut d s w bs z pre post u l ∧
      ∀ b ∈ plans, reading d (release table fs d plans s w bs xs a) pre (actual d w) b =
        some (l.amount (key d b),volume (paid (key d b)) pre) := by
  obtain ⟨u,l,point⟩ := report.signed.states.every _ _ split
  refine ⟨u,l,point,?_⟩
  intro b listed
  have one := report.all active b listed
  obtain ⟨v,r,_,_,same,read,_⟩ := one.physical _ _ split
  obtain ⟨rfl,rfl⟩ := NativeOperationReplay.Boundary.unique point same
  rw [reading,one.output]
  exact read

structure Reconciled (d : Settings n) (plans : List (Plan n)) (w : Store)
    (bs : List (Block p n)) (asset : AssetDefId) (pre : List LedgerEvent) (out : Statements) :
    Prop where
  distinct : ((group d asset plans).map (key d)).Nodup
  openings : tally d plans asset out pre (actual d w) = some (volume (gross d.protect asset) pre)
  maxima : tally d plans asset out pre Plan.maximum = some (volume (gross d.protect asset) pre)
  reserved : volume (gross d.protect asset) pre ≤ ((group d asset plans).map (reserve bs)).sum
  ceiling : ((group d asset plans).map (reserve bs)).sum ≤
    ((group d asset plans).map Plan.maximum).sum

theorem cut (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ []) (asset : AssetDefId) (split : events os = pre ++ post) :
    Reconciled d plans w bs asset pre (release table fs d plans s w bs xs a) := by
  have portfolio := report.signed.requests.payment.signed.payment.signed.payment.history.credentials.portfolio
  have bounds := (portfolio.totals asset pre post split).2
  have funded (k : Iroha.AssetKey) (q : Nat)
      (cover : WalletRows.Covers (some (project k (events os))) q) :
      Prefixes (delta k) q pre := by
    have full := cover _ rfl
    rw [(NativeWalletMovements.amounts _ _).1,split,FundingPlan.split] at full
    exact FundingPlan.prefixes.mp full.1
  refine ⟨?_,(tally_iff report active split _).mpr ⟨?_,rfl⟩,
    (tally_iff report active split _).mpr ⟨?_,rfl⟩,bounds.1,bounds.2⟩
  · rw [← NativePortfolioProof.selected]
    exact List.Pairwise.filter _ (NativeDebitCover.covered_iff.mp portfolio.coverage).1
  · intro b mem
    exact funded _ _ (report.all active b (List.mem_filter.mp mem).1).supported
  · intro b mem
    exact funded _ _ (report.all active b (List.mem_filter.mp mem).1).bounded

/-- Compare one offer per plan, in group order. Either list ending too
    soon fails, including an omitted empty statement for an idle plan. -/
private def align (ok : Plan n → List Flow → Bool) : List (Plan n) → List (List Flow) → Bool
  | [],[] => true
  | b :: more, ys :: rest => ok b ys && align ok more rest
  | _,_ => false

def check (d : Settings n) (plans : List (Plan n)) (asset : AssetDefId)
    (result : Option (List Record)) (offered : List (List Flow)) :=
  result.isSome && align (fun b => NativeWalletCheck.check d plans (target d b) result)
    (group d asset plans) offered

theorem denied (d : Settings n) (plans : List (Plan n)) (asset : AssetDefId)
    (offered : List (List Flow)) : check d plans asset none offered = false :=
  rfl

def spent (offered : List (List Flow)) := (offered.map (FundingPlan.paid id)).sum

variable {offered : List (List Flow)}

private theorem aligned {ok : Plan n → List Flow → Bool} {value : Plan n → List Flow}
    (each : ∀ b ∈ plans, ∀ ys, ok b ys = true ↔ ys = value b) :
    align ok plans offered = true ↔ offered = plans.map value := by
  induction plans generalizing offered with
  | nil => cases offered <;> simp [align]
  | cons b rest ih =>
    have next {us : List (List Flow)} := ih (offered := us) (fun _ mem => each _ (List.mem_cons_of_mem _ mem))
    cases offered <;> simp [align,each b List.mem_cons_self,next]

theorem check_iff (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ []) :
    check d plans asset (NativeRequest.release table fs d plans s w bs xs a) offered = true ↔
      offered = (group d asset plans).map (fun b => project (key d b) (events os)) := by
  rw [check,report.signed.requests.released,Option.isSome_some,Bool.true_and]
  apply aligned
  intro b mem ys
  have one := report.all active b (List.mem_filter.mp mem).1
  rw [NativeWalletCheck.exact_check,NativeWalletSelection.result_of one.selected,Option.some.injEq]
  exact eq_comm

/-- The final calculation on the left uses only the checked lists. There
    is no opening amount, event position or ledger input to `spent`. -/
theorem final (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ [])
    (ok : check d plans asset (NativeRequest.release table fs d plans s w bs xs a) offered = true) :
    spent offered = volume (gross d.protect asset) (events os) ∧
      spent offered ≤ ((group d asset plans).map (reserve bs)).sum ∧
      ((group d asset plans).map (reserve bs)).sum ≤ ((group d asset plans).map Plan.maximum).sum := by
  have portfolio := report.signed.requests.payment.signed.payment.signed.payment.history.credentials.portfolio
  obtain ⟨total,bounds⟩ := portfolio.totals asset (events os) [] (List.append_nil _).symm
  have eq : spent offered = volume (gross d.protect asset) (events os) := by
    rw [spent,(check_iff report active).mp ok,List.map_map,total]
    exact congrArg List.sum (List.map_congr_left fun b mem =>
      (report.all active b (List.mem_filter.mp mem).1).spent)
  exact ⟨eq,eq.symm ▸ bounds⟩

end SoraSwap.NativeWalletTotals

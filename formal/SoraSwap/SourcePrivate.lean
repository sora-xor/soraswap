/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceScope

/-!
Each calculation receives a projection for one request. The coordinator
collects the results in commit order. A failed calculation fails the batch
replay. The estimator separately counts an unquoted request as zero.
-/
namespace SoraSwap.SourcePrivate
open SourceScope (Defaults Keys restrict)
open SourceBatch (Inputs Tick)
open SourceAudit (calculate reconstruct fromModel)
open SourceReplay (replay requests)
open SourceBudget (amount value)
open SourceCertificate (Result)
open Ledger (Action Asset State)
open RequestBook (Ticket book remaining)
open MultiSigner (Step invocations ledger)
open PostedHistory (Policy posted Batch)
open SignerTimeline (Population)
open AssetPath (Site Rule)

variable {n : Nat} {p : Population} {env : Inputs n} {s : State n} {xs : List (Step p n)}

abbrev View (n : Nat) := Ticket → Inputs n

def isolate (env : Inputs n) (f : Ticket → Defaults n) : View n :=
  fun key => restrict env [key] (f key)

def collect (v : View n) (ks : Keys) : Option (List (Batch n)) :=
  ks.mapM (fun key => calculate (v key) key)

def run (v : View n) (s : State n) (ks : Keys) : Option (State n) := do
  let bs ← collect v ks
  Ledger.run (fun _ _ => true) s (bs.flatMap Batch.ops)

def sum (v : View n) (coin : Asset) (metric : Action n → Nat) (ks : Keys) :=
  (ks.map (fun key => value (v key) coin metric key)).sum

theorem ordered (env : Inputs n) (f : Ticket → Defaults n) (ks : Keys) :
    collect (isolate env f) ks = reconstruct env ks := by
  unfold collect reconstruct
  induction ks with
  | nil => rfl
  | cons key rest ih =>
    obtain ⟨k,q⟩ := key
    rw [List.mapM_cons,List.mapM_cons,ih,
      SourceScope.calculate_eq env (f (k,q)) (show (k,q) ∈ [(k,q)] from List.mem_cons_self)]
    rfl

theorem ledger_eq (env : Inputs n) (f : Ticket → Defaults n) (s : State n) (ks : Keys) :
    run (isolate env f) s ks = replay env s ks := by
  rw [run,replay,ordered]

theorem total (env : Inputs n) (f : Ticket → Defaults n) (a : Asset)
    (metric : Action n → Nat) (ks : Keys) :
    sum (isolate env f) a metric ks = amount env a metric ks := by
  unfold sum amount
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨k,q⟩ _
  simp only [value,isolate,
    SourceScope.predict_eq env (f (k,q)) (show (k,q) ∈ [(k,q)] from List.mem_cons_self)]

structure Exact (v : View n) (s : State n) (xs : List (Step p n)) : Prop where
  batches : collect v (requests s xs) = some (posted s xs)
  closing : run v s (requests s xs) = some (ledger s xs)
  actual : ∀ a m, sum v a m (requests s xs) =
    AssetHistory.total a m (AssetHistory.journal s (invocations xs))
  reconcile : ∀ a m, sum v a m (book xs) =
    sum v a m (requests s xs) + sum v a m (remaining xs (requests s xs))

theorem exact (ok : Result env s xs) (f : Ticket → Defaults n) :
    Exact (isolate env f) s xs := by
  constructor
  · rw [ordered,ok.exact.exactBatches]
  · rw [ledger_eq,ok.exact.exactState]
  · intro a m
    rw [total,ok.actual]
  · intro a m
    rw [total,total,total,ok.split]

def Checked (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (d : Policy n) (word : AssetIntent.Ticket → List Site)
    (pool : AssetIntent.Ticket → SwapIntent.Venue n)
    (hub : AssetIntent.Ticket → N3xIntent.Snapshot n)
    (ticks : AssetIntent.Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n)),
    d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users AssetSignatures.all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users AssetSignatures.all d.resolve hub) = true →
    (posted s xs).all (HookEvidence.check d ticks) = true →
    EffectAudit.accept d.users s xs (WriterAudit.permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    ∀ l r, xs = l ++ r → ∀ f,
      Exact (isolate (fromModel d ⟨entries,table,fs,word,pool,hub⟩ ticks) f) s l

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (ok : SourceCertificate.Checked entries table fs) : Checked entries table fs := by
  intro n p d word pool hub ticks s xs aligned swaps hubs hooks audit codec l r split f
  exact exact (ok d word pool hub ticks s xs aligned swaps hubs hooks audit codec l r split) f

end SoraSwap.SourcePrivate

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceBudget

/-! Repository specialization for all current public asset paths. -/
namespace SoraSwap.SourceCertificate
open SignerTimeline (Population)
open MultiSigner (Step)
open PostedHistory (Policy posted)
open SourceAudit (Reviewed fromModel)
open SourceReplay (Rebuilt requests)
open SourceBudget (amount Balances)
open SourceBatch (Inputs Tick)
open AssetIntent (Ticket)
open AssetSignatures (all)
open AssetPath (Rule Site)

structure Result {n : Nat} {p : Population} (env : Inputs n) (s : Ledger.State n)
    (xs : List (Step p n)) : Prop where
  exact : Rebuilt env s xs
  perBatch : ∀ b ∈ posted s xs, SourceAudit.Agrees env b
  perWallet : ∀ a, Balances env s xs a
  actual : ∀ a metric, amount env a metric (requests s xs) =
    AssetHistory.total a metric (AssetHistory.journal s (MultiSigner.invocations xs))
  split : ∀ a metric, amount env a metric (RequestBook.book xs) =
    amount env a metric (requests s xs) +
    amount env a metric (RequestBook.remaining xs (requests s xs))

theorem result {n : Nat} {p : Population} {d : Policy n} {m : WriterAmounts.Model n}
    {ticks : Ticket → Option (Tick n)} {s : Ledger.State n} {xs : List (Step p n)}
    (ok : Reviewed d m ticks s xs) : Result (fromModel d m ticks) s xs := by
  have replay := SourceReplay.verified ok
  exact ⟨replay,fun _ => SourceAudit.occurrence ok,SourceBudget.balances replay,
    SourceBudget.exact replay,SourceBudget.split replay⟩

def Checked (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (d : Policy n) (word : Ticket → List Site)
    (pool : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (ticks : Ticket → Option (Tick n)) (s : Ledger.State n) (xs : List (Step p n)),
    d.approvals.all (AssetAlignment.review d.network d.users all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users all d.resolve hub) = true →
    (posted s xs).all (HookEvidence.check d ticks) = true →
    EffectAudit.accept d.users s xs (WriterAudit.permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    ∀ l r, xs = l ++ r →
      Result (fromModel d ⟨entries,table,fs,word,pool,hub⟩ ticks) s l

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (abi : AssetABI.Complete entries all)
    (bindings : AssetBinding.Complete table all fs)
    (inventory : AmountBindingCoverage.Checked table all fs) :
    Checked entries table fs := by
  intro n p d word pool hub ticks s xs aligned swaps hubs hooks ok codec l r split
  have whole : Reviewed d ⟨entries,table,fs,word,pool,hub⟩ ticks s xs :=
    ⟨⟨abi,bindings,inventory,aligned,swaps,hubs⟩,ok,codec,hooks⟩
  exact result (whole.before split)

end SoraSwap.SourceCertificate

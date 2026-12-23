/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceStatement
import SoraSwap.SharedSafety

/-!
Authenticate each private contribution with the original execution audit.
Even for an earlier statement, key protection ranges over the full history.
-/
namespace SoraSwap.SourceProtection
open Ledger (State)
open SignerTimeline (Population)
open MultiSigner (Step ledger events)
open SourceScope (Defaults)
open SourcePrivate (View isolate Exact)
open SourceReplay (requests)
open SourceStatement (one project actual statement)
open SourceAudit (fromModel)
open SourceBatch (Tick Inputs)
open PostedHistory (Policy posted batch)
open SharedSafety (Secure Coherent)
open AssetPath (Site Rule)
open RequestBook (Ticket)

variable {n : Nat} {p : Population} {s : State n} {xs l r : List (Step p n)}
  {d : Policy n} {env : Inputs n} {v : View n} {key : Ticket}

def Origin (v : View n) (s : State n) (xs : List (Step p n)) (key : Ticket) :=
  ∃ before x after t req,
    xs = before ++ .invoke x :: after ∧
    Ledger.run x.inv.auth (ledger s before) x.inv.ops = some t ∧ x.inv.ops ≠ [] ∧
    x.tag = some (key.1,req) ∧ req.val = key.2 ∧
    Secure xs before after t key.1 req ∧
    ∀ w a, one v w a key = some (project w a x.inv.ops)

theorem origin (directory : Coherent (events xs))
    (ok : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (exact : SourceCertificate.Result env s xs) (f : Ticket → Defaults n)
    (hit : key ∈ requests s xs) : Origin (isolate env f) s xs key := by
  obtain ⟨b,mem,tag⟩ := List.mem_filterMap.mp hit
  obtain ⟨k,q,id,_,calculated⟩ := exact.perBatch _ mem
  obtain ⟨l,x,r,t,split,rfl,ran,active⟩ := EdHistory.occurrence mem
  obtain ⟨j,req,called,_,_,safe⟩ := SharedSafety.atCall directory ok split ran active
  simp only [batch,called,Option.map_some,Option.some.injEq] at tag id
  subst key
  cases id
  refine ⟨l,x,r,t,req,split,ran,active,called,rfl,safe,?_⟩
  intro w a
  have same := SourceScope.calculate_eq env (f (k,req.val))
    (show (k,req.val) ∈ [(k,req.val)] from List.mem_cons_self)
  rw [one,isolate,← same,calculated]
  rfl

structure Protected (v : View n) (s : State n) (xs l : List (Step p n)) : Prop where
  localReplay : Exact v s l
  exact : ∀ w a, statement v s l w a = some ⟨actual s l w a,(ledger s l).balance a w⟩
  each : ∀ key ∈ requests s l, Origin v s xs key

theorem Protected.secret (safe : Protected v s xs l) (hit : key ∈ requests s l) :
    SharedSafety.Protected xs key.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,secure,_⟩ := safe.each _ hit
  exact secure.privateKey

def Checked (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (d : Policy n) (word : AssetIntent.Ticket → List Site)
    (pool : AssetIntent.Ticket → SwapIntent.Venue n)
    (hub : AssetIntent.Ticket → N3xIntent.Snapshot n)
    (ticks : AssetIntent.Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n)),
    d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users AssetSignatures.all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users AssetSignatures.all d.resolve hub) = true →
    (posted s xs).all (HookEvidence.check d ticks) = true →
    Coherent (events xs) →
    SharedSafety.accept d.users s xs (WriterAudit.permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    ∀ l r, xs = l ++ r → ∀ f,
      Protected (isolate (fromModel d ⟨entries,table,fs,word,pool,hub⟩ ticks) f) s xs l

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (proof : SourceCertificate.Checked entries table fs) : Checked entries table fs := by
  intro n p d word pool hub ticks s xs aligned swaps hubs hooks directory ok codec l r split f
  have cuts := proof d word pool hub ticks s xs aligned swaps hubs hooks (Bool.and_eq_true_iff.mp ok).2 codec
  have localReplay := SourcePrivate.exact (cuts l r split) f
  refine ⟨localReplay,SourceStatement.exact localReplay,?_⟩
  intro key hit
  apply origin directory ok (cuts xs [] (List.append_nil _).symm) f
  rw [requests,SourceAudit.keys,split,PostedHistory.append,List.filterMap_append]
  exact List.mem_append_left _ hit

end SoraSwap.SourceProtection

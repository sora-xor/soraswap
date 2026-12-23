/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityChain

/-! Strict composition. The trusted reader verifies finality, successful
transaction inclusions and the complete D7 archive against the ordinary
writes root of this same execution. The extracted tapes stay private. -/
namespace SoraSwap.QuantityCoverage
open StateRoot (Bytes)
open KeyedReceipt (Cut Pin)
open KeyedWorld (World)
open QuantitySource (Entry)
open MultiSigner (Step Directory Call ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State)
open EffectAudit (batches Permits expected)
open AssetEmission (Rules)
open EventIdentity (Index)

structure Evidence extends EventCoverage.Evidence where
  source : List Entry
  tokens : QuantityLifecycle.Tables

structure Authority extends parent : EventCoverage.Authority where
  archive : Cut → KeyedCoverage.Capture → List Entry → Prop
  owns : Cut → Nat → Bytes → Bytes → Entry → Prop

structure Authentic (auth : Authority) (e : Evidence) (actual : List Bytes)
    (u v : World) : Prop where
  block : EventCoverage.Authentic auth.parent e.toEvidence actual u v
  archive : auth.archive e.cut e.transactions e.source
  original : ∀ (i : Nat) (row : KeyedCoverage.Row) (y : Entry), e.transactions.rows[i]? = some row →
    e.source[i]? = some y → auth.owns e.cut i row.transaction.payload row.transaction.signature y
  tokens : QuantityLifecycle.Safe e.cut u v e.tokens

variable {n : Nat} {pop : Population}

def review (pin : Pin) (users : Directory) (r : Rules n) (d : Index n)
    (derive : CredentialBinding.Derive) (s : State n) (xs : List (Step pop n))
    (allow : Permits n) (plans : QuantitySource.Directory) (e : Evidence) :=
  let bs := batches s (inputs xs)
  EventCoverage.review true pin users r d derive s xs allow e.toEvidence &&
    QuantitySource.complete e.source &&
    QuantityLifecycle.check e.cut r.keys (expected allow bs) e.tokens &&
    QuantityChain.check pin.network r.keys e.tokens plans s bs e.source

def Joint (auth : Authority) (e : Evidence) (pin : Pin) (fields : SignerAudit.Decoders)
    (i : Nat) (x : Call n) (y : Entry) :=
  ∃ row : KeyedCoverage.Row, e.transactions.rows[i]? = some row ∧
    row.transaction.index = i ∧ row.output = i ∧ e.source[i]? = some y ∧ y.index = i ∧
    auth.success e.cut i i row.transaction.payload row.transaction.signature ∧
    auth.owns e.cut i row.transaction.payload row.transaction.signature y ∧
    KeyedJournal.linked fields pin x row.transaction = true

structure Verified (auth : Authority) (pin : Pin) (entries : List AssetAccess.Entry)
    (users : Directory) (r : Rules n) (d : Index n) (derive : CredentialBinding.Derive)
    (s : State n) (xs : List (Step pop n)) (allow : Permits n) (plans : QuantitySource.Directory)
    (e : Evidence) (u v : World) (actual : List Bytes) : Prop where
  events : EventCoverage.Verified auth.parent true pin entries users r d derive s xs allow
    e.toEvidence u v actual
  backed : Ledger.Backed s
  accepted : EffectAudit.accept users s xs allow = true
  archive : auth.archive e.cut e.transactions e.source
  order : QuantitySource.Exact e.source
  tokens : QuantityLifecycle.Verified r.keys (expected allow (batches s (inputs xs))) e.tokens u v
  sizes : e.source.length = e.transactions.inputCount ∧ e.source.length = e.transactions.outputCount
  chain : QuantityChain.check pin.network r.keys e.tokens plans s (batches s (inputs xs))
    e.source = true
  joint : ∀ (i : Nat) x y, (batches s (inputs xs))[i]? = some x → e.source[i]? = some y →
    Joint auth e pin pop.fields i x y

variable {auth : Authority} {pin : Pin} {entries : List AssetAccess.Entry} {users : Directory}
  {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive} {s t : State n}
  {xs l tail : List (Step pop n)} {allow : Permits n} {plans : QuantitySource.Directory}
  {e : Evidence} {u v : World} {actual : List Bytes} {x : Call n}

theorem checked (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (backed : Ledger.Backed s) (native : Authentic auth e actual u v)
    (ok : review pin users r d derive s xs allow plans e = true) :
    Verified auth pin entries users r d derive s xs allow plans e u v actual := by
  simp only [review,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨events,order⟩,tokens⟩,chain⟩ := ok
  have prior := EventCoverage.checked approved mapped backed native.block events
  have positions := QuantitySource.checked order
  have same := QuantityChain.size chain
  obtain ⟨_,left,right,coverage⟩ := prior.exact rfl
  have accepted := events
  simp only [EventCoverage.review,Bool.and_eq_true] at accepted
  refine ⟨prior,backed,accepted.1.1.1.1.1.1,native.archive,positions,
    QuantityLifecycle.checked native.block.state.1 native.tokens tokens,
    ⟨same.symm.trans left.symm,same.symm.trans right.symm⟩,chain,?_⟩
  intro i x y call atSource
  have h := (List.getElem?_eq_some_iff.mp call).choose
  obtain ⟨w,row,atCall,atRow,input,output,success,linked⟩ :=
    (coverage i).mp (.inl (left.symm ▸ h))
  cases Option.some.inj (call.symm.trans atCall)
  exact ⟨row,atRow,input,output,atSource,positions.position i y atSource,success,
    native.original i row y atRow atSource,linked⟩

theorem signed (pass : Verified auth pin entries users r d derive s xs allow plans e u v actual)
    (part : xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    let i := (batches s (inputs l)).length
    ∃ y p k req, Joint auth e pin pop.fields i x y ∧
      x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧ plans k req.val = some p ∧
      SpendAudit.Origin k l req ∧
      QuantityTape.check pin.network r.keys e.tokens p y x.inv.auth (ledger s l) x.inv.ops = true := by
  obtain ⟨hit,y,p,source,plan,tape⟩ := QuantityChain.atCall pass.chain part ran active
  obtain ⟨k,req,tag,issued,origin,_⟩ := pass.events.signed.origin _ _ _ _ part ran active
  exact ⟨y,p,k,req,pass.joint _ _ _ hit source,tag,issued,
    by simpa only [QuantitySource.approved,tag,Option.bind_some] using plan,origin,tape⟩

/-- Conversely, no original quantity effect can be outside the ordered
principal instructions of a selected successful call. -/
theorem original (pass : Verified auth pin entries users r d derive s xs allow plans e u v actual)
    {i j : Nat} {y : Entry} {raw : QuantityFact.Fact Bytes}
    (atCall : e.source[i]? = some y) (atEffect : y.effects[j]? = some raw) :
    let bs := batches s (inputs xs)
    ∃ x p left o right a z fact, bs[i]? = some x ∧ Joint auth e pin pop.fields i x y ∧
      QuantitySource.approved plans x = some p ∧ x.inv.ops = left ++ o :: right ∧
      QuantityFact.monetary o = true ∧ QuantityTape.count left = j ∧
      Ledger.run x.inv.auth (QuantityChain.advance s (bs.take i)) left = some a ∧
      Ledger.step x.inv.auth a o = some z ∧ QuantityTape.Paid r.keys e.tokens p y a z o j raw fact := by
  obtain ⟨w,p,call,plan,tape⟩ := QuantityChain.all pass.chain atCall
  obtain ⟨left,o,right,a,z,f,fields⟩ := QuantityTape.covered tape atEffect
  exact ⟨w,p,left,o,right,a,z,f,call,pass.joint _ _ _ call atCall,plan,fields⟩

end SoraSwap.QuantityCoverage

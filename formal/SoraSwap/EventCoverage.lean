/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventIdentity

/-! The same authenticated execution supplies successful transaction rows,
the external event commitment and both complete-State endpoints. Strict
mode additionally requires every input and typed output to be selected. -/
namespace SoraSwap.EventCoverage
open StateRoot (Word Bytes)
open KeyedReceipt (Cut Pin)
open KeyedCoverage (Capture)
open KeyedAssets (Checkpoint)
open KeyedWorld (World)
open EventProjection (Indexed project)
open EventTree (frames commit Bound)
open AssetEmission (Rules presence)
open EventIdentity (Index)
open MultiSigner (Directory Step events ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State)
open EffectAudit (Permits batches expected)

structure Authority extends KeyedCoverage.Authority where
  emitted : EventProjection.Emitted

structure Evidence where
  cut : Cut
  transactions : Capture
  anchor : Option (Nat × Word)
  originals : List Bytes
  tables : Checkpoint

/-- Trusted callbacks must authenticate the same block independently.
Binding is needed only for the finite event frames and selected State
witnesses. Authority and actual world images are absent from the checker. -/
structure Authentic (auth : Authority) (e : Evidence) (actual : List Bytes)
    (u v : World) : Prop where
  successes : KeyedCoverage.Authentic auth.toAuthority e.cut e.transactions
  events : auth.emitted e.cut actual
  anchored : e.anchor = commit actual
  binding : Bound (frames e.originals) (frames actual)
  state : KeyedAssets.Safe e.cut u v e.tables

variable {n : Nat} {pop : Population}

def review (strict : Bool) (pin : Pin) (users : Directory) (r : Rules n) (d : Index n)
    (derive : CredentialBinding.Derive) (s : State n) (xs : List (Step pop n))
    (allow : Permits n) (e : Evidence) :=
  let bs := batches s (inputs xs)
  let js := expected allow bs
  EffectAudit.accept users s xs allow &&
  CredentialBinding.accept derive (events xs) &&
  (!strict || KeyedCoverage.complete e.transactions) &&
  KeyedJournal.check pop.fields pin e.cut bs e.transactions.records &&
  KeyedAssets.check e.cut r.keys e.tables s (ledger s xs) js &&
  EventIdentity.check r.keys d js &&
  match EventProjection.check EventWire.decode e.anchor e.originals with
  | none => false
  | some rows => EventJournal.check r e.tables s js rows

structure Corresponds (r : Rules n) (d : Index n) (b : Checkpoint)
    (s t : State n) (js : AssetHistory.Journal n) (actual : List Bytes) (rows : List Indexed) : Prop where
  original : project EventWire.decode 0 actual = some rows
  order : rows.Pairwise (fun x y => x.position < y.position)
  positions : ∀ x ∈ rows, x.position < actual.length
  aligned : EventIdentity.check r.keys d js = true
  journal : EventJournal.Realized r b s (presence b.initial) js rows t (presence b.final)
  decoded : EventIdentity.decode d r.resolve rows = some (js.map Prod.snd)

structure Verified (auth : Authority) (strict : Bool) (pin : Pin)
    (entries : List AssetAccess.Entry) (users : Directory) (r : Rules n) (d : Index n)
    (derive : CredentialBinding.Derive) (s : State n) (xs : List (Step pop n))
    (allow : Permits n) (e : Evidence) (u v : World) (actual : List Bytes) : Prop where
  selected : e.cut.pin = pin ∧ e.cut.global = true ∧ 2 ≤ pin.height
  exact : strict = true → KeyedCoverage.Covered auth.toAuthority e.cut e.transactions
    pop.fields pin (batches s (inputs xs))
  distinct : (e.transactions.records.map KeyedJournal.Record.payload).Nodup
  credentials : CredentialGuard.Secure CredentialGuard.allUsers (events xs) ∧
    CredentialBinding.Bound derive (events xs)
  signed : EffectAudit.Verified entries users s xs allow
  confirmed : ∀ l x tail t, xs = l ++ .invoke x :: tail →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    KeyedJournal.Posted (e.transactions.source auth.toAuthority) pin e.cut e.transactions.records
      derive s l x allow
  state : KeyedAssets.Verified r.keys e.tables s (ledger s xs)
    (expected allow (batches s (inputs xs))) u v
  conserved : let js := expected allow (batches s (inputs xs))
    ∀ op ∈ js, KeyedAccounting.Conserved r.keys e.tables op.2.asset js
  complete : auth.emitted e.cut actual ∧ e.originals = actual
  observed : ∃ rows, Corresponds r d e.tables s (ledger s xs)
    (expected allow (batches s (inputs xs))) actual rows

variable {auth : Authority} {strict : Bool} {pin : Pin} {entries : List AssetAccess.Entry}
  {users : Directory} {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive}
  {s : State n} {xs : List (Step pop n)} {allow : Permits n} {e : Evidence}
  {u v : World} {actual : List Bytes}

theorem checked (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (backed : Ledger.Backed s) (native : Authentic auth e actual u v)
    (ok : review strict pin users r d derive s xs allow e = true) :
    Verified auth strict pin entries users r d derive s xs allow e u v actual := by
  simp only [review,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨effects,keys⟩,all⟩,order⟩,tables⟩,aligned⟩,pass⟩ := ok
  obtain ⟨_,sel,scope,height,_,_,distinct,signed,state,accounts,confirmed⟩ :=
    KeyedJournal.certified approved mapped effects backed keys
      (KeyedCoverage.included native.successes) order native.state tables
  split at pass <;> try contradiction
  rename_i rows checkedRows
  rw [native.anchored] at checkedRows
  obtain ⟨same,projected⟩ := EventProjection.exact native.binding checkedRows
  obtain ⟨ordered,positions⟩ := EventProjection.ordered projected
  have trace := EventJournal.checked state signed.closing pass
  refine ⟨⟨sel,scope,height⟩,?_,distinct,CredentialBinding.accept_iff.mp keys,
    signed,confirmed,state,accounts,
    ⟨native.events,same⟩,rows,projected,ordered,?_,aligned,trace,EventIdentity.amounts aligned trace⟩
  · intro full
    exact KeyedCoverage.coverage native.successes (by simpa [full] using all) order
  · intro row seen
    simpa using (positions row seen).2

/-- The accepted event projection independently recovers the ordered
principal operations of the successful calls with all repetitions. -/
theorem operations
    (pass : Verified auth strict pin entries users r d derive s xs allow e u v actual) :
    ∃ rows, project EventWire.decode 0 actual = some rows ∧
      EventIdentity.decode d r.resolve rows =
        some ((MultiSigner.journal s xs).map MultiSigner.Row.op) := by
  obtain ⟨rows,seen⟩ := pass.observed
  have exact := seen.decoded
  rw [pass.signed.ordered,List.map_map] at exact
  exact ⟨rows,seen.original,exact⟩

end SoraSwap.EventCoverage

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedJournal

/-! A stricter profile for blocks made entirely of the audited successful
Network batches. Input and typed-output positions are different domains.
Require both counts and every position, including in an empty block. -/
namespace SoraSwap.KeyedCoverage
open KeyedJournal (Record Posted linked)
open KeyedReceipt (Cut Pin)
open KeyedAssets (Registry Checkpoint)
open StateRoot (Bytes)
open MultiSigner (Call Step Directory events ledger)
open EffectAudit (batches expected Permits)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State)

/-- The owner authenticates both tree counts and each joint input/output
proof, using the same certified execution for every row. -/
structure Authority where
  counts : Cut → Nat → Nat → Prop
  success : Cut → Nat → Nat → Bytes → Bytes → Prop

structure Row where
  transaction : Record
  output : Nat

structure Capture where
  inputCount : Nat
  outputCount : Nat
  rows : List Row

def Capture.records (c : Capture) := c.rows.map Row.transaction

def Capture.source (c : Capture) (auth : Authority) : KeyedJournal.Source :=
  ⟨fun cut => auth.counts cut c.inputCount c.outputCount,
    fun cut i payload sig => ∃ j, auth.success cut i j payload sig⟩

def Authentic (auth : Authority) (cut : Cut) (c : Capture) :=
  auth.counts cut c.inputCount c.outputCount ∧
  ∀ row ∈ c.rows, auth.success cut row.transaction.index row.output
    row.transaction.payload row.transaction.signature

def complete (c : Capture) :=
  decide (c.inputCount = c.rows.length ∧ c.outputCount = c.rows.length ∧
    c.records.map Record.index = List.range c.rows.length ∧
    c.rows.map Row.output = List.range c.rows.length)

variable {n : Nat} {pop : Population} {auth : Authority} {cut : Cut}
  {pin : Pin} {c : Capture} {bs : List (Call n)} {fields : SignerAudit.Decoders}

theorem included (native : Authentic auth cut c) :
    KeyedJournal.Authentic (c.source auth) cut c.records := by
  refine ⟨native.1,?_⟩
  intro rec mem
  obtain ⟨row,seen,rfl⟩ := List.mem_map.mp mem
  exact ⟨row.output,native.2 row seen⟩

/-- Every position in either commitment has a batch, an input and a
successful output at that exact index. Conversely, no position outside
the commitments can be assigned to a batch. -/
def Covered (auth : Authority) (cut : Cut) (c : Capture) (fields : SignerAudit.Decoders)
    (pin : Pin) (bs : List (Call n)) :=
  auth.counts cut c.inputCount c.outputCount ∧
  c.inputCount = bs.length ∧ c.outputCount = bs.length ∧
  ∀ i : Nat, (i < c.inputCount ∨ i < c.outputCount) ↔
    ∃ x row, bs[i]? = some x ∧ c.rows[i]? = some row ∧
      row.transaction.index = i ∧ row.output = i ∧
      auth.success cut i i row.transaction.payload row.transaction.signature ∧
      linked fields pin x row.transaction = true

theorem coverage (native : Authentic auth cut c) (all : complete c = true)
    (ok : KeyedJournal.check fields pin cut bs c.records = true) :
    Covered auth cut c fields pin bs := by
  obtain ⟨size,other,left,right⟩ := of_decide_eq_true all
  obtain ⟨len,pos⟩ := KeyedJournal.positions (Bool.and_eq_true_iff.mp ok).2
  simp only [Capture.records,List.length_map] at len
  refine ⟨native.1,size.trans len.symm,other.trans len.symm,?_⟩
  intro i
  rw [size,other,or_self]
  constructor
  · intro hi
    have hb : i < bs.length := len.symm ▸ hi
    have call := List.getElem?_eq_getElem hb
    obtain ⟨rec,hit,matched⟩ := pos i _ call
    simp only [Capture.records,List.getElem?_map,List.getElem?_eq_getElem hi,
      Option.map_some,Option.some.injEq] at hit
    subst rec
    have first := congrArg (fun l => l[i]?) left
    have last := congrArg (fun l => l[i]?) right
    have bound : i < (List.range c.rows.length).length := by simpa
    simp only [Capture.records,List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem bound,List.getElem_range,Option.map_some,
      Option.some.injEq] at first last
    have success := native.2 _ (List.getElem_mem hi)
    rw [first,last] at success
    exact ⟨_,_,call,List.getElem?_eq_getElem hi,first,last,success,matched⟩
  · rintro ⟨_,row,_,hit,_⟩
    exact (List.getElem?_eq_some_iff.mp hit).choose

variable {users : Directory} {xs : List (Step pop n)} {s : State n}
  {allow : Permits n} {derive : CredentialBinding.Derive}
  {entries : List AssetAccess.Entry} {reg : Registry n} {b : Checkpoint}
  {u v : KeyedWorld.World}

/-- Exact transaction coverage is stronger than selective inclusion.
It still requires faithful execution observations inside each output. -/
theorem block (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (ok : EffectAudit.accept users s xs allow = true) (backed : Ledger.Backed s)
    (keys : CredentialBinding.accept derive (events xs) = true)
    (native : Authentic auth cut c) (all : complete c = true)
    (order : KeyedJournal.check pop.fields pin cut (batches s (inputs xs)) c.records = true)
    (safe : KeyedAssets.Safe cut u v b)
    (checked : KeyedAssets.check cut reg b s (ledger s xs)
      (expected allow (batches s (inputs xs))) = true) :
    let bs := batches s (inputs xs)
    let js := expected allow bs
    cut.pin = pin ∧ cut.global = true ∧ 2 ≤ pin.height ∧
    Covered auth cut c pop.fields pin bs ∧ (c.records.map Record.payload).Nodup ∧
    EffectAudit.Verified entries users s xs allow ∧
    KeyedAssets.Verified reg b s (ledger s xs) js u v ∧
    (∀ e ∈ js, KeyedAccounting.Conserved reg b e.2.asset js) ∧
    ∀ l x r t, xs = l ++ .invoke x :: r →
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
      Posted (c.source auth) pin cut c.records derive s l x allow := by
  obtain ⟨_,selected,scope,height,_,_,distinct,effects,state,conserved,posted⟩ :=
    KeyedJournal.certified approved mapped ok backed keys (included native) order safe checked
  exact ⟨selected,scope,height,coverage native all order,distinct,effects,state,conserved,posted⟩

def synthetic (i j : Nat) : Row := ⟨⟨i,[i.toUInt8],[]⟩,j⟩

theorem examples :
    complete ⟨0,0,[]⟩ = true ∧
    complete ⟨0,1,[]⟩ = false ∧
    complete ⟨2,2,[synthetic 0 0,synthetic 1 1]⟩ = true ∧
    complete ⟨2,2,[synthetic 0 0]⟩ = false ∧
    complete ⟨1,2,[synthetic 0 0]⟩ = false ∧
    complete ⟨2,1,[synthetic 0 0]⟩ = false ∧
    complete ⟨2,2,[synthetic 0 0,synthetic 2 1]⟩ = false ∧
    complete ⟨2,2,[synthetic 0 1,synthetic 1 0]⟩ = false ∧
    complete ⟨2,2,[synthetic 0 0,synthetic 1 0]⟩ = false := by decide +kernel

end SoraSwap.KeyedCoverage

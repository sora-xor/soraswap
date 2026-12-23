/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentStart
import SoraSwap.MixedBinding

/-! Flat V1 argument records for the seven supported writer field kinds.
Every field in the signed schema contributes one pointer word. A method
without parameters uses the absent record and no argument table. -/
namespace SoraSwap.CodeC10ArgumentRecord
open CodeC10ArgumentHeap (Cursor Output Valid Split)
open CodeC10ArgumentStart (install start bank memory arguments)
open CodeC10Region (Memory)
open CodeC10ControlStep (Bank)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)
open AssetValues (Values)
open AssetIntent (Ticket)
open AssetABI (Param)
open AssetSignatures (all)

def rows : Option Bytes → List Bytes
  | none => []
  | some raw => (EntryRecord.restore raw).2

def restore (p : Profile) (d : UInt16) (params : List Param) (b : Bank) (m : Memory) := do
  let ts ← arguments b m
  let atoms ← MixedRows.restore p d ts
  NumericRecord.restore params atoms

structure Encoded (p : Profile) (d : UInt16) (t : Ticket) (vs : Values)
    (candidate : Option Bytes) : Prop where
  declared : t.signature ∈ all
  typed : AssetValues.decode t.args t.signature.params = some vs
  canonical : AssetValues.decode (ArgumentOperands.canonical t) t.signature.params = some vs
  absent : candidate = none ↔ t.signature.params = []
  present : ∀ raw, candidate = some raw → MixedBinding.Record p d t vs raw
  aligned : MixedRows.Aligned p d vs (rows candidate)

variable {p : Profile} {d : UInt16} {t : Ticket} {vs : Values} {candidate : Option Bytes}
  {entries : List AssetAccess.Entry} {network : Bytes} {users : MultiSigner.Directory}

theorem encoded (abi : AssetABI.Complete entries all) (valid : AssetIntent.Valid network users all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (built : MixedBinding.expected p d t = some candidate) : Encoded p d t vs candidate := by
  have canon := (ArgumentOperands.typed abi valid t.signature.params).trans typed
  have checked := NumericRecord.checked typed
  simp only [MixedBinding.expected,canon,Option.bind_eq_bind,Option.bind_some] at built
  have absent := MixedRecord.absent (p := p) (d := d) checked
  rw [built,Option.some.injEq] at absent
  have present : ∀ raw, candidate = some raw → MixedBinding.Record p d t vs raw := by
    intro raw eq
    have ok := (MixedRecord.exact (MixedRows.parsed typed) checked
      (EntrySchema.live _ valid.declared)).mp (built.trans (congrArg some eq))
    refine ⟨ok,?_⟩
    rw [MixedBinding.recover,MixedRecord.project,ok.content.read,Option.bind_some]
    exact NumericRecovery.canonical abi valid typed
  refine ⟨valid.declared,typed,canon,absent,present,?_⟩
  cases candidate with
  | some raw => exact (present raw rfl).encoded.content
  | none =>
    have len := checked.size
    rw [NumericRecord.atoms,List.length_map,absent.mp rfl] at len
    rw [List.length_eq_zero_iff.mp len]
    exact ⟨rfl,by simp [rows],rfl,by simp⟩

variable {c : Cursor} {m : Memory} {o : Output} {count : Nat}

theorem bounds (h : Encoded p d t vs candidate) :
    (rows candidate).length = t.signature.params.length ∧
    (rows candidate).length ≤ 13 ∧ ∀ x ∈ rows candidate, 0 < x.length ∧ x.length ≤ 336 := by
  have len := (NumericRecord.checked h.typed).size
  rw [NumericRecord.atoms,List.length_map] at len
  have eq := h.aligned.count.trans len
  refine ⟨eq,?_,?_⟩
  · rw [eq]; exact (EntrySchema.live _ h.declared).1
  intro x mem
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  have lt : i < vs.length := by
    rw [← h.aligned.count]
    exact (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨y,atY,verified⟩ := h.aligned.atIndex i _ _ (List.getElem?_eq_getElem lt)
  cases Option.some.inj (atY.symm.trans hit)
  exact ⟨CodeC10ArgumentBytes.positive verified,verified.bound⟩

theorem room (h : Encoded p d t vs candidate) (m : Memory)
    (limit : 0 < count ∧ count ≤ 8192) (valid : Valid c)
    (space : c.heap + 4472 + 8*count ≤ 0x200000) :
    ∃ o, install c m (rows candidate) count = some o := by
  obtain ⟨_,len,bounded⟩ := bounds h
  exact CodeC10ArgumentStart.available valid (by omega) bounded limit (by omega) m

theorem fresh (h : Encoded p d t vs candidate) (m : Memory)
    (limit : 0 < count ∧ count ≤ 8192) :
    ∃ o, install CodeC10ArgumentHeap.fresh m (rows candidate) count = some o := by
  apply room h m limit (by decide)
  unfold CodeC10ArgumentHeap.fresh
  simp only
  omega

structure Live (p : Profile) (d : UInt16) (t : Ticket) (vs : Values)
    (candidate : Option Bytes) (o : Output) (count : Nat) (b : Bank) : Prop where
  record : Encoded p d t vs candidate
  width : o.words.length = t.signature.params.length
  words : CodeC10ArgumentWords.read (memory o) ((bank o count b) 10).toNat
    ((bank o count b) 11).toNat = o.words
  distinct : Split o.words (rows candidate)
  bytes : arguments (bank o count b) (memory o) = some (rows candidate)
  decoded : restore p d t.signature.params (bank o count b) (memory o) = some vs
  field : ∀ (i : Nat) key v, vs[i]? = some (key,v) →
    t.args.lookup key = some v.text ∧
    ∃ w raw, o.words[i]? = some w ∧ (rows candidate)[i]? = some raw ∧
      CodeC10WordMemory.load (memory o) (((bank o count b) 10).toNat+8*i) = w ∧
      CodeC10ArgumentBytes.envelope (memory o) w.toNat = some raw ∧
      MixedAtom.Verified p d v raw

theorem live (h : Encoded p d t vs candidate) (b : Bank)
    (built : install c m (rows candidate) count = some o) :
    Live p d t vs candidate o count b := by
  obtain ⟨valid,hit,fits⟩ := CodeC10ArgumentStart.accepted.mp built
  have packed := CodeC10ArgumentHeap.packed valid hit
  have bytes := CodeC10ArgumentStart.envelopes built h.aligned b
  refine ⟨h,packed.count.trans (bounds h).1,CodeC10ArgumentStart.readWords built b,
    packed.apart,bytes,?_,?_⟩
  · simp only [restore,bytes,h.aligned.read,Option.bind_eq_bind,Option.bind_some,
      (NumericRecord.checked h.typed).roundtrip]
  intro i key v pos
  obtain ⟨raw,get,ver⟩ := h.aligned.atIndex i _ _ pos
  obtain ⟨w,word,load,_,stored⟩ := CodeC10ArgumentStart.copied built get
  have r10 := (CodeC10ArgumentStart.registers fits packed.valid b).1
  exact ⟨((AssetValues.decoded h.typed).2 _ (List.mem_of_getElem? pos)).1,
    w,raw,word,get,by rw [r10]; exact load,CodeC10ArgumentBytes.exact ver stored,ver⟩

theorem unique {vs' : Values} {t' : Ticket} {second : Option Bytes} {b b' : Bank}
    {o' : Output} {count' : Nat}
    (x : Live p d t vs candidate o count b) (y : Live p d t' vs' second o' count' b')
    (schema : t.signature.params = t'.signature.params)
    (same : arguments (bank o count b) (memory o) =
      arguments (bank o' count' b') (memory o')) : vs = vs' := by
  have first := x.decoded
  rw [restore,schema,same] at first
  exact Option.some.inj (first.symm.trans y.decoded)

end SoraSwap.CodeC10ArgumentRecord

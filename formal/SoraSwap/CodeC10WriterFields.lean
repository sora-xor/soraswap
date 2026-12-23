/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10IntervalOutput

/-!
Complete argument coverage for a writer whose response was checked with
every ABI key. Payload order may differ from ABI order. Each signed pair
has one ABI position and one typed envelope at that position in the entry
table. Exclusions concern the checked response and its supported readings.
-/
namespace SoraSwap.CodeC10WriterFields
open CodeC10GuestCalls (Invocation)
open CodeC10Guest (execute setup current)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run)
open CodeC10ArgumentOutput (Field representations covers)
open CodeC10IntervalOutput (Hidden)
open AssetIntent (Ticket)
open AssetValues (Value Values)
open IdSyntax (Profile)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open ClientEcho (utf8)

def atSlot (j : Invocation) (i : Nat) :=
  let w := CodeC10WordMemory.load j.mem ((j.regs 10).toNat + 8*i)
  CodeC10ArgumentBytes.envelope j.mem w.toNat

structure Installed (p : Profile) (d : UInt16) (c : Codecs) (j : Invocation) (t : Ticket)
    (raw : Bytes) (i : Nat) (key : String) (v : Value) (wire : Bytes) : Prop where
  position : t.signature.params[i]? = some ⟨key,v.kind⟩
  signed : (key,v.text) ∈ t.args
  typed : ∃ vs, AssetValues.decode t.args t.signature.params = some vs ∧
    vs[i]? = some (key,v) ∧ Field p d j t vs key v wire
  loaded : atSlot j i = some wire
  hidden : Hidden (representations c v wire) raw

structure Full (p : Profile) (d : UInt16) (c : Codecs) (j : Invocation) (t : Ticket)
    (raw : Bytes) : Prop where
  payload : AssetPayload.encode t.args = t.fields "payload"
  absent : t.fields "payload" = none ↔ t.signature.params = []
  keys : (t.args.map Prod.fst).Perm t.signature.keys
  distinct : (t.args.map Prod.fst).Nodup
  declared : t.signature.keys.Nodup
  names : ∀ k, (∃ s, (k,s) ∈ t.args) ↔ k ∈ t.signature.keys
  arity : (j.regs 11).toNat = t.signature.params.length
  table : ∃ z, CodeC10Region.table (j.regs 10).toNat t.signature.params.length = some z
  indexed : ∀ i : Nat, i < (j.regs 11).toNat → ∃ k v wire, Installed p d c j t raw i k v wire

variable {n i : Nat} {r : Run n Word} {p : Profile} {d : UInt16} {c : Codecs}
  {j : Invocation} {t : Ticket} {raw bs view part packet : Bytes} {vs : Values}
  {key value form : String} {v : Value}

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,_,rest,rfl⟩ := ok
    exact congrArg Nat.succ (ih rest)

private theorem widths {params : List AssetABI.Param} {atoms : List NumericRecord.Atom}
    (ok : NumericRecord.restore params atoms = some vs) : atoms.length = params.length := by
  induction params generalizing atoms vs with
  | nil => cases atoms <;> simp_all [NumericRecord.restore]
  | cons param ps ih =>
    cases atoms with
    | nil => contradiction
    | cons atom tail =>
      obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp ok
      split at read
      · contradiction
      obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp read
      exact congrArg Nat.succ (ih rest)

/-- Count the words actually consumed by the guest entry decoder, and
recover the corresponding argument region from its descriptor. -/
theorem entry (loaded : CodeC10ArgumentOutput.read p d j r = some (t,vs)) :
    (j.regs 11).toNat = t.signature.params.length ∧
    ∃ z, CodeC10Region.table (j.regs 10).toNat t.signature.params.length = some z := by
  unfold CodeC10ArgumentOutput.read at loaded
  cases one : PostedHistory.posted r.s r.xs with
  | nil => rw [one] at loaded; contradiction
  | cons b rest =>
    rw [one] at loaded
    cases rest with
    | cons => contradiction
    | nil =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at loaded
      obtain ⟨⟨_,_⟩,_,_,_,_,go,_,restored,rfl,rfl⟩ := loaded
      obtain ⟨f,started,init⟩ := Option.bind_eq_some_iff.mp go
      cases init
      simp only [CodeC10ArgumentRecord.restore,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at restored
      obtain ⟨_,words,_,atoms,typed⟩ := restored
      have len := (mapped words).trans ((mapped atoms).trans (widths typed))
      simp only [CodeC10ArgumentWords.read,List.length_map,List.length_range] at len
      change (j.regs 11).toNat = _ at len
      obtain ⟨_,_,_,_,_,_,_,region,_,count,_⟩ :=
        CodeC10Directory.sourced (CodeC10Guest.admitted started).1
      change (j.regs 11).toNat = _ at count
      rw [← count,len] at region
      exact ⟨len,_,region⟩

theorem Installed.nameAt (h : Installed p d c j t raw i key v packet) :
    t.signature.keys[i]? = some key := by
  rw [AssetABI.Signature.keys,List.getElem?_map,h.position]
  rfl

/-- No parameter may be dropped from the signed schema. The physical
index is determined by the ABI key, independently of payload order. -/
theorem full {network : CanonicalRequest.Bytes} {users : MultiSigner.Directory}
    {sigs : List AssetABI.Signature} {entries : List AssetAccess.Entry}
    (valid : AssetIntent.Valid network users sigs t) (cert : AssetABI.Complete entries sigs)
    (args : ∃ vs, CodeC10ArgumentOutput.read p d j r = some (t,vs) ∧
      AssetValues.decode t.args t.signature.params = some vs ∧
      ∀ key ∈ t.signature.keys, ∃ v wire, Field p d j t vs key v wire ∧
        Hidden (representations c v wire) raw) : Full p d c j t raw := by
  obtain ⟨vs,loaded,typed,protectedFields⟩ := args
  obtain ⟨len,table⟩ := entry loaded
  obtain ⟨shape,_,signed,_⟩ := AssetValues.complete cert valid typed
  obtain ⟨payload,perm,distinct,names,absent⟩ := valid.payload cert
  have declared := (cert.safe _ valid.declared).1
  refine ⟨payload,absent,perm,distinct,declared,names,len,table,?_⟩
  intro i lt
  have bound : i < t.signature.keys.length := by
    rw [AssetABI.Signature.keys,List.length_map,← len]
    exact lt
  let k := t.signature.keys[i]
  obtain ⟨v,wire,field,safe⟩ := protectedFields k (List.getElem_mem bound)
  obtain ⟨a,w,hit,word,envelope⟩ := field.2.2.2.2.2
  have pos : t.signature.params[a]? = some ⟨k,v.kind⟩ := by
    rw [← shape,AssetValues.schema,List.getElem?_map,hit]
    rfl
  have found : t.signature.keys[a]? = some k := by
    rw [AssetABI.Signature.keys,List.getElem?_map,pos]
    rfl
  have same : i = a := (List.Nodup.getElem?_inj bound declared).mp
    ((List.getElem?_eq_getElem bound).trans found.symm)
  subst a
  refine ⟨k,v,wire,pos,signed _ (List.mem_of_getElem? hit),⟨vs,typed,hit,field⟩,?_,safe⟩
  simp only [atSlot,word,envelope]

theorem Full.size (h : Full p d c j t raw) : t.args.length = (j.regs 11).toNat := by
  simpa [AssetABI.Signature.keys,h.arity] using h.keys.length_eq

/-- A writer with no parameters has no signed pairs, no payload,
a zero-width table and a null table address. -/
theorem Full.zero (h : Full p d c j t raw) (none : t.signature.params = []) :
    t.args = [] ∧ t.fields "payload" = Option.none ∧ (j.regs 11).toNat = 0 ∧
    (j.regs 10).toNat = 0 := by
  obtain ⟨_,table⟩ := h.table
  refine ⟨List.length_eq_zero_iff.mp ?_,h.absent.mpr none,?_,?_⟩
  · rw [h.size,h.arity,none]; rfl
  · rw [h.arity,none]; rfl
  · exact (CodeC10Region.extent table).2.2.2.2.2 (by rw [none]; rfl)

theorem Full.unique (h : Full p d c j t raw) {a : Nat} {v' : Value} {wire' : Bytes}
    (first : Installed p d c j t raw i key v packet)
    (second : Installed p d c j t raw a key v' wire') :
    i = a ∧ v = v' ∧ packet = wire' := by
  have lt := (List.getElem?_eq_some_iff.mp first.nameAt).1
  have eq := (List.Nodup.getElem?_inj lt h.declared).mp (first.nameAt.trans second.nameAt.symm)
  subst a
  obtain ⟨_,typed,hit,_⟩ := first.typed
  obtain ⟨_,typed',hit',_⟩ := second.typed
  cases Option.some.inj (typed.symm.trans typed')
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj (hit.symm.trans hit'))).2,
    Option.some.inj (first.loaded.symm.trans second.loaded)⟩

theorem Full.argument (h : Full p d c j t raw) (member : (key,value) ∈ t.args) :
    ∃ i v wire, Installed p d c j t raw i key v wire ∧ v.text = value := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem ((h.names key).mp ⟨value,member⟩)
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [AssetABI.Signature.keys,List.length_map,← h.arity] at bound
  obtain ⟨k,v,b,installed⟩ := h.indexed i bound
  cases Option.some.inj (installed.nameAt.symm.trans hit)
  exact ⟨i,v,b,installed,(Prod.mk.inj (AssetABI.unique h.distinct installed.signed member rfl)).2⟩

/-- Resolve an actual payload position to its unique ABI position,
preserving the signed spelling even when the positions differ. -/
theorem Full.pair (h : Full p d c j t raw) (pos : t.args[i]? = some (key,value)) :
    ∃ a v wire, Installed p d c j t raw a key v wire ∧ v.text = value ∧
      ∀ b u packet, Installed p d c j t raw b key u packet → b = a ∧ u = v ∧ packet = wire := by
  obtain ⟨a,v,w,installed,spelling⟩ := h.argument (List.mem_of_getElem? pos)
  exact ⟨a,v,w,installed,spelling,fun _ _ _ other => h.unique other installed⟩

theorem Full.parameter (h : Full p d c j t raw) {kind : AssetABI.Kind}
    (pos : t.signature.params[i]? = some ⟨key,kind⟩) :
    ∃ v wire, Installed p d c j t raw i key v wire ∧ v.kind = kind := by
  obtain ⟨k,v,b,installed⟩ := h.indexed i (by
    rw [h.arity]
    exact (List.getElem?_eq_some_iff.mp pos).1)
  cases Option.some.inj (installed.position.symm.trans pos)
  exact ⟨v,b,installed,rfl⟩

theorem Installed.verified (h : Installed p d c j t raw i key v packet) :
    v.text ≠ "" ∧ MixedAtom.Verified p d v packet := by
  obtain ⟨_,_,_,field⟩ := h.typed
  exact ⟨field.2.2.1,field.2.2.2.2.1⟩

theorem Full.text (h : Full p d c j t raw) (member : (key,value) ∈ t.args)
    (cut : List.IsInfix bs raw) (seen : CurlRelease.Reading bs view)
    (fragment : List.IsInfix part view) : ¬List.IsInfix (utf8 value) part := by
  obtain ⟨_,_,_,installed,rfl⟩ := h.argument member
  exact installed.hidden _ (covers installed.verified.1 (.inl rfl)) bs cut view part seen fragment

theorem Full.encoded (h : Full p d c j t raw) (member : (key,value) ∈ t.args)
    (nonempty : form ≠ "")
    (encoded : form = value ∨ form = c.jsonEscape value ∨ form = c.urlQuote value ∨
      form = c.base64 value)
    (cut : List.IsInfix bs raw) (seen : CurlRelease.Reading bs view)
    (fragment : List.IsInfix part view) : ¬List.IsInfix (utf8 form) part := by
  obtain ⟨_,_,_,installed,rfl⟩ := h.argument member
  exact installed.hidden _ (covers nonempty encoded) bs cut view part seen fragment

/-- Exclude the envelope actually read from any in-bounds word. -/
theorem Full.wire (h : Full p d c j t raw) (lt : i < (j.regs 11).toNat)
    (loaded : atSlot j i = some packet)
    (cut : List.IsInfix bs raw) (seen : CurlRelease.Reading bs view)
    (fragment : List.IsInfix part view) : ¬List.IsInfix packet part := by
  obtain ⟨_,_,_,installed⟩ := h.indexed i lt
  cases Option.some.inj (loaded.symm.trans installed.loaded)
  exact installed.hidden _ List.mem_cons_self bs cut view part seen fragment

/-- The same guarantee for the canonical envelope computed directly
from a decoded signed argument, without a supplied index. -/
theorem Full.binary (h : Full p d c j t raw)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (get : vs.lookup key = some v)
    (encoded : MixedAtom.encode p d (NumericRecord.atom v) = some packet)
    (cut : List.IsInfix bs raw) (seen : CurlRelease.Reading bs view)
    (fragment : List.IsInfix part view) : ¬List.IsInfix packet part := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem (AssetValues.field typed get).1
  obtain ⟨_,_,installed,_⟩ := h.parameter hit
  obtain ⟨_,typed',_,field⟩ := installed.typed
  cases Option.some.inj (typed.symm.trans typed')
  cases Option.some.inj (get.symm.trans field.1)
  cases Option.some.inj (encoded.symm.trans installed.verified.2.stored)
  exact installed.hidden _ List.mem_cons_self bs cut view part seen fragment

end SoraSwap.CodeC10WriterFields

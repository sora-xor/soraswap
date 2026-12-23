/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Descriptors
import NativeC10StateSchema

/-!
Construct the C10 publisher frame from an admitted local image with a
nonempty entry and state table. The embedded interface carries fourteen
fields, with a different order from the fourteen signing fields.
-/
namespace SoraSwap.NativeC10Projection
open NoritoChecksum (Bytes little read)
open NativeC10Compact (pack fields Fits sizeOK vector)
open NativeC10Values (sequence present)
open NativeC10Envelope (Slots slots frame)
open CodeC10Policy (Loaded)

structure Embedded where
  name : Bytes
  compiler : Bytes
  abi : Bytes
  features : Bytes
  hints : Bytes
  permissions : Bytes
  events : Bytes
  translations : Bytes
  entries : Bytes
  auxiliary : Bytes
  states : Bytes
  errors : Bytes
  enums : Bytes
  messages : Bytes
  deriving DecidableEq

def source (s : Embedded) := [s.name,s.compiler,s.abi,s.features,s.hints,s.permissions,s.events,
  s.translations,s.entries,s.auxiliary,s.states,s.errors,s.enums,s.messages]

def interfaceBytes (f : Loaded) : Bytes :=
  let h := CodeC10Header.body (CodeC10Image.header f.file)
  CodeC10Header.octets h.size h.raw

def embedded (f : Loaded) : Option Embedded := do
  let [a,b,c,d,e,g,h,i,j,k,l,m,n,o] ← NativeC10Compact.parse 14 (interfaceBytes f) | none
  return ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩

def detach (raw : Bytes) : Option (Bytes × Nat) := do
  let xs ← NativeC10Compact.parse 13 raw
  let pc := xs[12]?.getD []
  guard (pc.length = 8 ∧ read pc % 4 = 0)
  return (fields (xs.take 12),read pc)

def optional (data : Bytes) : Bytes :=
  if data = little 8 0 then [0] else present data

def payload (code : Nat) (s : Embedded) (rows : List (Bytes × Nat)) (states : Bytes) :
    Slots :=
  ⟨present s.name,present (little 32 code),present s.abi,present s.compiler,
    present s.features,s.hints,s.permissions,s.events,present (vector (rows.map Prod.fst)),
    present states,optional s.errors,s.enums,optional s.messages,optional s.translations⟩

def project (f : Loaded) (code : Nat) : Option Slots := do
  let s ← embedded f
  let entries ← sequence s.entries
  let rows ← entries.mapM detach
  let states ← NativeC10StateSchema.project s.states
  guard (code < 256^32 ∧ entries ≠ [] ∧ s.states ≠ little 8 0 ∧
    s.abi = little 32 CodeC10Header.abi ∧ s.features = little 8 0 ∧
    rows.map Prod.snd = f.directory.map (·.address))
  return payload code s rows states

variable {f : Loaded} {s : Embedded} {k : Nat} {p : Slots} {a b : Bytes} {pc : Nat}

theorem captured : embedded f = some s ↔
    Fits (source s) ∧ fields (source s) = interfaceBytes f := by
  constructor
  · intro hit
    obtain ⟨xs,ok,h⟩ := Option.bind_eq_some_iff.mp hit
    split at h
    · cases Option.some.inj h
      exact (NativeC10Compact.exact.mp ok).2
    · contradiction
  · rintro ⟨fits,eq⟩
    have h : NativeC10Compact.parse 14 (interfaceBytes f) = some (source s) :=
      NativeC10Compact.exact.mpr ⟨rfl,fits,eq⟩
    rw [embedded,h]
    rfl

theorem detached (hit : detach a = some (b,pc)) :
    ∃ (head : List Bytes) (last : Bytes), head.length = 12 ∧ last.length = 8 ∧ pc % 4 = 0 ∧ read last = pc ∧
      Fits (head ++ [last]) ∧ a = fields (head ++ [last]) ∧ b = fields head ∧
      a = b ++ pack last := by
  obtain ⟨xs,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨size,fit,eq⟩ := NativeC10Compact.exact.mp ok
  let head := xs.take 12
  let last := xs[12]?.getD []
  have count : head.length = 12 := by simp [head,size]
  have cut : xs = head ++ [last] := by
    have len : (xs.drop 12).length = 1 := by simp [size]
    obtain ⟨z,tail⟩ := List.length_eq_one_iff.mp len
    have one : some z = xs[12]? := by simpa [tail] using List.head?_drop (l := xs) (i := 12)
    have h : last = z := by simp [last,← one]
    rw [h,← tail]
    exact (List.take_append_drop ..).symm
  simp only [guard,Option.bind_eq_bind] at rest
  split at rest
  · rename_i bound
    obtain ⟨_,_,pair⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pair)
    rw [cut] at fit eq
    refine ⟨head,last,count,bound.1,bound.2,rfl,fit,eq.symm,rfl,?_⟩
    rw [← eq]
    simp [fields,head]
  · contradiction

structure Derived (f : Loaded) (code : Nat) (p : Slots) : Prop where
  captured : ∃ s entries rows states, embedded f = some s ∧ sequence s.entries = some entries ∧
    entries.mapM detach = some rows ∧ NativeC10StateSchema.project s.states = some states ∧
    (code < 256^32 ∧ entries ≠ [] ∧ s.states ≠ little 8 0 ∧
      s.abi = little 32 CodeC10Header.abi ∧ s.features = little 8 0 ∧
      rows.map Prod.snd = f.directory.map (·.address)) ∧
    p = payload code s rows states

theorem derived : project f k = some p ↔ Derived f k p := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def]
  constructor
  · rintro ⟨src,input,items,es,rows,entries,states,converted,result⟩
    split at result
    · rename_i ok
      obtain ⟨_,_,eq⟩ := result
      exact ⟨src,items,rows,states,input,es,entries,converted,ok,(Option.some.inj eq).symm⟩
    · simp at result
  · rintro ⟨src,items,rows,states,input,es,entries,converted,ok,rfl⟩
    exact ⟨src,input,items,es,rows,entries,states,converted,by simp [ok]⟩

theorem projection (ok : Derived f k p) :
    ∃ s rows states, Fits (source s) ∧ fields (source s) = interfaceBytes f ∧
      NativeC10StateSchema.project s.states = some states ∧ p = payload k s rows states ∧
      rows.map Prod.snd = f.directory.map (·.address) ∧
      ∀ pre row post, rows = pre ++ row :: post →
        ∃ (before pieces : List Bytes) (last : Bytes) (after : List Bytes), before.length = pre.length ∧
          sequence s.entries = some (before ++ (fields (pieces ++ [last])) :: after) ∧
          pieces.length = 12 ∧ last.length = 8 ∧ read last = row.2 ∧ row.2 % 4 = 0 ∧
          row.1 = fields pieces := by
  obtain ⟨s,es,rows,states,h,esOK,steps,stateOK,bounds,eq⟩ := ok.captured
  obtain ⟨fit,bytes⟩ := captured.mp h
  refine ⟨s,rows,states,fit,bytes,stateOK,eq,bounds.2.2.2.2.2,?_⟩
  intro pre row post cut
  rw [cut] at steps
  obtain ⟨left,data,right,items,count,hit,_⟩ := NativeC10Descriptors.occurrence steps
  obtain ⟨parts,last,len,size,aligned,offset,_,all,signed,_⟩ :=
    detached (b := row.1) (pc := row.2) hit
  exact ⟨left,parts,last,right,count,by rw [esOK,items,all],len,size,offset,aligned,signed⟩

theorem fixed (ok : Derived f k p) :
    k < 256^32 ∧ p.code = present (little 32 k) ∧
      p.abi = present (little 32 CodeC10Header.abi) ∧ p.features = present (little 8 0) := by
  obtain ⟨s,_,_,_,_,_,_,_,⟨small,_,_,abi,features,_⟩,rfl⟩ := ok.captured
  simp [payload,small,abi,features]

end SoraSwap.NativeC10Projection

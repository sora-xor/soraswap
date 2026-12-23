/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Values

/-!
Project the admitted CNTR state sequence to the C10 manifest sequence.
The compiler stores type trees in byte vectors with fixed little-endian
lengths. Map children are compact fields. Tuples and named structs use
ordered sequences. The manifest stores the formatted type as a string.
The supported cases cover this corpus. Artifact admission is responsible
for semantic restrictions on the declarations, names and map keys.
-/
namespace SoraSwap.NativeC10StateSchema
open NoritoChecksum (Bytes little)
open NativeC10Compact (sizeOK pack split Fits fields parse vector)
open NativeC10Values (string sequence counted)
open ClientEcho (utf8)

def box (bs : Bytes) := little 8 bs.length ++ bs

def unbox (bs : Bytes) : Option Bytes :=
  let body := bs.drop 8
  if sizeOK body ∧ box body = bs then some body else none

def pair (bs : Bytes) : Option (Bytes × Bytes) := do
  let [a,b] ← parse 2 bs | none
  return (a,b)

def named (bs : Bytes) : Option (String × Bytes) := do
  let (a,b) := split bs
  guard (sizeOK a ∧ pack a ++ b = bs)
  let name ← string (pack a)
  return (name,b)

def scalar (tag : UInt8) : Option String :=
  match tag.toNat with
  | 0 => some "int"
  | 1 => some "decimal"
  | 2 => some "quantity"
  | 5 => some "bytes"
  | 7 => some "AccountId"
  | 8 => some "AssetDefinitionId"
  | 12 => some "Name"
  | _ => none

def member (child : Bytes → Option String) (raw : Bytes) : Option String := do
  let data ← unbox raw
  let (name,ty) ← named data
  let value ← child ty
  return name ++ ": " ++ value

def node (child : Bytes → Option String) (tag : UInt8) (data : Bytes) : Option String := do
  if tag = 14 then
    let items ← sequence data
    let names ← items.mapM child
    return "(" ++ String.intercalate ", " names ++ ")"
  else if tag = 15 then
    let (name,rest) ← named data
    let items ← sequence rest
    let names ← items.mapM (member child)
    return name ++ "{" ++ String.intercalate ", " names ++ "}"
  else if tag = 16 then
    let (k,v) ← pair data
    let key ← child k
    let value ← child v
    return "StateMap<" ++ key ++ ", " ++ value ++ ">"
  else
    guard (data = [])
    scalar tag

def label : Nat → Bytes → Option String
  | 0,_ => none
  | n+1,raw => do
    let tag :: data ← unbox raw | none
    node (label n) tag data

def descriptor (raw : Bytes) : Option Bytes := do
  let (id,ty) ← pair raw
  let name ← string id
  let text ← label 256 ty
  let out := [pack (utf8 name),pack (utf8 text)]
  guard (Fits out)
  return fields out

def project (raw : Bytes) : Option Bytes := do
  let input ← sequence raw
  let output ← input.mapM descriptor
  guard (Fits output)
  return vector output

variable {raw a b : Bytes} {name text : String} {n : Nat}

theorem unboxed : unbox raw = some a ↔ sizeOK a ∧ box a = raw := by
  constructor
  · unfold unbox
    dsimp only
    split
    · rename_i ok
      rintro hit
      cases Option.some.inj hit
      exact ok
    · simp
  · rintro ⟨ok,rfl⟩
    simp [unbox,box,List.drop_left' (NoritoChecksum.length ..),ok]

theorem paired : pair raw = some (a,b) ↔ Fits [a,b] ∧ fields [a,b] = raw := by
  constructor
  · intro h
    obtain ⟨xs,seen,hit⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨len,ok,eq⟩ := NativeC10Compact.exact.mp seen
    match xs with
    | [x,y] =>
      have same : (x,y) = (a,b) := Option.some.inj hit
      cases same
      exact ⟨ok,eq⟩
    | [] | [_] | _::_::_::_ => simp at len
  · rintro ⟨ok,rfl⟩
    have seen : parse 2 (fields [a,b]) = some [a,b] :=
      NativeC10Compact.exact.mpr ⟨rfl,ok,rfl⟩
    simp [pair,seen]

theorem named_iff : named raw = some (name,b) ↔
    sizeOK (utf8 name) ∧ pack (utf8 name) ++ b = raw := by
  constructor
  · intro hit
    unfold named at hit
    generalize split raw = p at hit
    obtain ⟨x,y⟩ := p
    simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,NativeC10Values.text] at hit
    split at hit
    · rename_i ok
      obtain ⟨_,_,t,seen,eq⟩ := hit
      have same : (t,y) = (name,b) := Option.some.inj eq
      cases same
      exact ⟨seen.1,by rw [seen.2,ok.2]⟩
    · simp at hit
  · rintro ⟨ok,rfl⟩
    have seen : string (pack (utf8 name)) = some name := NativeC10Values.text.mpr ⟨ok,rfl⟩
    simp [named,NativeC10Compact.separated ok,guard,ok,seen]

inductive Ordered {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Ordered R [] []
  | cons {x y xs ys} : R x y → Ordered R xs ys → Ordered R (x::xs) (y::ys)

variable {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}

theorem ordered {f : α → Option β} (spec : ∀ i o, f i = some o ↔ R i o) :
    xs.mapM f = some ys ↔ Ordered R xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro hit
      cases Option.some.inj hit
      exact .nil
    · intro rel
      cases rel
      rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,spec,ih]
    constructor
    · rintro ⟨y,head,tail,rest,eq⟩
      cases Option.some.inj eq
      exact .cons head rest
    · intro rel
      cases rel with
      | cons h t => exact ⟨_,h,_,t,rfl⟩

theorem count (rel : Ordered R xs ys) : xs.length = ys.length := by
  induction rel <;> simp_all

theorem position {x : α} (rel : Ordered R xs ys) (hit : xs[n]? = some x) :
    ∃ y, ys[n]? = some y ∧ R x y := by
  induction rel generalizing n with
  | nil => simp at hit
  | cons head _ ih =>
    cases n with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,rfl,head⟩
    | succ n => exact ih hit

/- The specification uses canonical input bytes and a recursive relation
on type names, independent of the splitter and its error paths. -/
def Sequence (data : Bytes) (items : List Bytes) :=
  items.length < 256^8 ∧ Fits items ∧ vector items = data

def Member (rel : Bytes → String → Prop) (input : Bytes) (result : String) :=
  ∃ data, (sizeOK data ∧ box data = input) ∧
    ∃ name child, (sizeOK (utf8 name) ∧ pack (utf8 name) ++ child = data) ∧
      ∃ value, rel child value ∧ name ++ ": " ++ value = result

def Node (rel : Bytes → String → Prop) (tag : UInt8) (data : Bytes) (result : String) : Prop :=
  if tag = 14 then
    ∃ items, Sequence data items ∧ ∃ names, Ordered rel items names ∧
      "(" ++ String.intercalate ", " names ++ ")" = result
  else if tag = 15 then
    ∃ name rest, (sizeOK (utf8 name) ∧ pack (utf8 name) ++ rest = data) ∧
      ∃ items, Sequence rest items ∧ ∃ names, Ordered (Member rel) items names ∧
        name ++ "{" ++ String.intercalate ", " names ++ "}" = result
  else if tag = 16 then
    ∃ k v, (Fits [k,v] ∧ fields [k,v] = data) ∧
      ∃ key, rel k key ∧ ∃ value, rel v value ∧
        "StateMap<" ++ key ++ ", " ++ value ++ ">" = result
  else data = [] ∧ scalar tag = some result

def Form : Nat → Bytes → String → Prop
  | 0,_,_ => False
  | n+1,bs,result => ∃ tag data, (sizeOK (tag::data) ∧ box (tag::data) = bs) ∧
      Node (Form n) tag data result

variable {child : Bytes → Option String} {rel : Bytes → String → Prop}

theorem member_iff (spec : ∀ i o, child i = some o ↔ rel i o) (i : Bytes) (o : String) :
    member child i = some o ↔ Member rel i o := by
  simp only [member,Member,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    unboxed,named_iff,spec,Option.pure_def,Option.some.injEq]

theorem node_iff (spec : ∀ i o, child i = some o ↔ rel i o) (tag : UInt8) (data : Bytes) :
    node child tag data = some text ↔ Node rel tag data text := by
  unfold node Node
  split
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,counted,Sequence,ordered spec,
      Option.pure_def,Option.some.injEq]
  · split
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,named_iff,
        counted,Sequence,ordered (member_iff spec),Option.pure_def,Option.some.injEq]
    · split
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,paired,spec,
          Option.pure_def,Option.some.injEq]
      · by_cases empty : data = [] <;> simp [guard,empty,Alternative.failure]

theorem formatted (n : Nat) (raw : Bytes) (text : String) :
    label n raw = some text ↔ Form n raw text := by
  induction n generalizing raw text with
  | zero => simp [label,Form]
  | succ n ih =>
    rw [label,Form]
    constructor
    · intro hit
      obtain ⟨bs,found,ok⟩ := Option.bind_eq_some_iff.mp hit
      cases bs with
      | nil => contradiction
      | cons tag data => exact ⟨tag,data,unboxed.mp found,(node_iff ih tag data).mp ok⟩
    · rintro ⟨tag,data,found,ok⟩
      exact Option.bind_eq_some_iff.mpr
        ⟨tag::data,unboxed.mpr found,(node_iff ih tag data).mpr ok⟩

def Row (input output : Bytes) :=
  ∃ id ty, (Fits [id,ty] ∧ fields [id,ty] = input) ∧
    ∃ name, (sizeOK (utf8 name) ∧ pack (utf8 name) = id) ∧
      ∃ text, Form 256 ty text ∧ Fits [pack (utf8 name),pack (utf8 text)] ∧
        fields [pack (utf8 name),pack (utf8 text)] = output

theorem row (i o : Bytes) : descriptor i = some o ↔ Row i o := by
  simp only [descriptor,Row,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,paired,
    NativeC10Values.text,formatted,guard,Option.pure_def,Option.some.injEq]
  simp

theorem exact : project raw = some b ↔
    ∃ input, Sequence raw input ∧ ∃ output, Ordered Row input output ∧ Sequence b output := by
  simp only [project,Sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,counted,ordered row,
    guard,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨is,seen,os,ok,h⟩
    split at h
    · rename_i sizes
      exact ⟨is,seen,os,ok,(count ok) ▸ seen.1,sizes,h.choose_spec.2⟩
    · simp at h
  · rintro ⟨is,seen,os,ok,_,sizes,eq⟩
    exact ⟨is,seen,os,ok,by simp [sizes,eq]⟩

theorem projected (ok : project raw = some b) :
    ∃ input output, sequence raw = some input ∧ sequence b = some output ∧
      input.length = output.length ∧
      ∀ (k : Nat) i, input[k]? = some i → ∃ o, output[k]? = some o ∧ Row i o := by
  obtain ⟨is,src,os,linked,dst⟩ := NativeC10StateSchema.exact.mp ok
  exact ⟨is,os,counted.mpr src,counted.mpr dst,count linked,fun _ _ hit => position linked hit⟩

theorem readable (r : Row a b) :
    ∃ id ty name text, parse 2 a = some [id,ty] ∧ string id = some name ∧
      Form 256 ty text ∧ parse 2 b = some [id,pack (utf8 text)] ∧
      string (pack (utf8 text)) = some text := by
  obtain ⟨id,ty,seen,name,read,text,ok,fits,eq⟩ := r
  have small := fits (pack (utf8 text)) (by simp)
  have bound : sizeOK (utf8 text) := Nat.lt_of_le_of_lt (by simp [pack]) small
  refine ⟨id,ty,name,text,NativeC10Compact.exact.mpr ⟨rfl,seen⟩,
    NativeC10Values.text.mpr read,ok,?_,NativeC10Values.text.mpr ⟨bound,rfl⟩⟩
  rw [← read.2]
  exact NativeC10Compact.exact.mpr ⟨rfl,fits,eq⟩

theorem rejected {input : List Bytes} (src : sequence raw = some input)
    (hit : input[n]? = some a) (bad : ∀ out, ¬ Row a out) : project raw = none := by
  cases ok : project raw with
  | none => rfl
  | some out =>
    obtain ⟨is,_,eq,_,_,atIndex⟩ := projected ok
    cases Option.some.inj (eq.symm.trans src)
    obtain ⟨_,_,possible⟩ := atIndex n _ hit
    exact False.elim (bad _ possible)

end SoraSwap.NativeC10StateSchema

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateRoot
import SoraSwap.MixedAtom

/-! Canonical KSV1 and KRV1 for pointer-only durable state. Tuple and
    struct fields are one atomic record under a single physical key. -/
namespace SoraSwap.StateRecord
open StateRoot (Bytes Word utf8)
open NoritoChecksum (little read field)
open AssetABI (Kind)
open AssetValues (Value)

inductive Shape where
  | scalar (k : Kind)
  | pot
  | position
  deriving DecidableEq

def Shape.fields : Shape → List (String × Kind)
  | .scalar k => [("",k)]
  | .pot => [("0",.quantity),("1",.decimal)]
  | .position => [("owner",.account),("bin",.integer),("shares",.quantity),
      ("debt_base",.decimal),("debt_quote",.decimal),
      ("credit_base",.quantity),("credit_quote",.quantity)]

def tag : Kind → UInt8
  | .integer => 0
  | .decimal => 1
  | .quantity => 2
  | .account => 7
  | .asset => 8
  | .domain => 10
  | .name => 12

def header (schema : Bytes) (flags : UInt8) (bs : Bytes) : Bytes :=
  [78,82,84,48,0,0] ++ schema ++ [0] ++ little 8 bs.length ++ field bs ++ [flags]

def wrap (schema : Bytes) (flags : UInt8) (payload : Bytes) :=
  let bs := little 8 payload.length ++ payload
  header schema flags bs ++ bs

def short (s : String) := (utf8 s).length.toUInt8 :: utf8 s

def Shape.schema (s : Shape) :=
  let nodes := s.fields.flatMap fun f => [5,tag f.2]
  let head : Bytes := match s with
    | .scalar _ => [1,0]
    | .pot => [3,0,1,2,0]
    | .position => [8,0,0] ++ short "DlmmPool::Position" ++ little 8 s.fields.length ++
        s.fields.flatMap fun f => ((short f.1).length.toUInt8 :: short f.1)
  wrap [252,83,211,223,56,243,180,187,186,181,81,94,100,22,131,19]
    (if s = .position then 2 else 0) (utf8 "KSV1" ++ head ++ nodes)

def Shape.digest (s : Shape) :=
  StateRoot.hash (StateRoot.domain "KOTODAMA_STATE_VALUE_SCHEMA_V1" ++ s.schema)

def stream (xs : List Bytes) : Bytes := xs.flatMap fun x => 2 :: (little 4 x.length ++ x)

def pack (schema : Word) (xs : List Bytes) :=
  wrap [24,116,185,197,165,45,228,62,55,180,67,53,163,201,125,59] 0
    (utf8 "KRV1" ++ schema.val ++ little 2 xs.length ++ stream xs)

/-- The subsequent equality against pack checks the entire frame. -/
def extract : Nat → Bytes → List Bytes
  | 0,_ => []
  | n+1,bs =>
    let len := read ((bs.drop 1).take 4)
    let rest := bs.drop 5
    rest.take len :: extract n (rest.drop len)

def parse (s : Shape) (raw : Bytes) : Option (List Bytes) :=
  let xs := extract s.fields.length (raw.drop 86)
  if raw.length ≤ 1048576 ∧ pack s.digest xs = raw then some xs else none

variable {s : Shape} {xs ys : List Bytes} {raw : Bytes} {n : Nat}

theorem extract_size (n : Nat) (raw : Bytes) : (extract n raw).length = n := by
  induction n generalizing raw <;> simp_all [extract]

theorem extracted (xs : List Bytes) (fits : ∀ x ∈ xs, x.length < 256^4) :
    extract xs.length (stream xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have len := NoritoChecksum.length 4 x.length
    have ok := NoritoChecksum.roundtrip (k := 4) (fits x List.mem_cons_self)
    have tail := ih (fun y hy => fits y (List.mem_cons_of_mem _ hy))
    have take : (little 4 x.length ++ (x ++ stream xs)).take 4 = little 4 x.length :=
      List.take_left' len
    have drop : (little 4 x.length ++ (x ++ stream xs)).drop 4 = x ++ stream xs :=
      List.drop_left' len
    have cons : stream (x :: xs) = 2 :: (little 4 x.length ++ (x ++ stream xs)) := by
      simp [stream]
    rw [List.length_cons,extract,cons]
    simp only [List.drop_succ_cons,List.drop_zero,take,drop,ok,List.take_left,List.drop_left,tail]

theorem payload (schema : Word) (xs : List Bytes) : (pack schema xs).drop 86 = stream xs := by
  unfold pack wrap
  generalize stream xs = data
  simp only [← List.append_assoc]
  apply List.drop_left'
  simp [header,NoritoChecksum.length,NoritoChecksum.field_size,schema.property,
    show (utf8 "KRV1").length = 4 by decide +kernel]

theorem exact (pass : parse s raw = some xs) :
    raw.length ≤ 1048576 ∧ pack s.digest xs = raw ∧ xs.length = s.fields.length := by
  simp only [parse] at pass
  split at pass
  · rename_i h
    cases pass
    exact ⟨h.1,h.2,extract_size ..⟩
  · contradiction

theorem complete (arity : xs.length = s.fields.length) (fits : ∀ x ∈ xs, x.length < 256^4)
    (small : (pack s.digest xs).length ≤ 1048576) :
    parse s (pack s.digest xs) = some xs := by
  unfold parse
  rw [payload,← arity,extracted xs fits,ite_eq_left ⟨small,rfl⟩]

def atom (p : IdSyntax.Profile) (d : UInt16) (k : Kind) (bs : Bytes) : Option Value := do
  let v ← NumericRecord.read (← MixedAtom.restore p d bs)
  if v.kind = k ∧ AssetValues.parse v.text k = some v ∧
      MixedAtom.encode p d (NumericRecord.atom v) = some bs then some v else none

theorem typed {k : Kind} {v : Value} {p : IdSyntax.Profile} {d : UInt16}
    (ok : atom p d k raw = some v) :
    v.kind = k ∧ MixedAtom.Verified p d v raw := by
  simp only [atom,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,x,_,eq⟩ := ok
  split at eq
  · rename_i h
    cases eq
    exact ⟨h.1,(MixedAtom.exact (h.1.symm ▸ h.2.1 : AssetValues.parse v.text v.kind = some v)).mp h.2.2⟩
  · contradiction

end SoraSwap.StateRecord

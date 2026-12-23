/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinImage
import SoraSwap.AssetValues
import SoraSwap.Privacy

/-!
Ordered quote_bin arguments after extracting string leaves. Match each
source name and type in declaration order. This interface concerns the
ordered fields, without assuming a particular network request envelope.
-/
namespace SoraSwap.CodeBinPayload
open AssetABI (Kind Param Signature)
open AssetPayload (Fields)
open AssetValues (Value parse)
open CodeBinEval (Arguments Host query)
open CodeImage (File)

def signature : Signature := ⟨"dlmm.dlmm_router.quote_bin", [
  ⟨"reserve_base",.quantity⟩, ⟨"reserve_quote",.quantity⟩, ⟨"amount_in",.quantity⟩,
  ⟨"fee_pips",.integer⟩, ⟨"bin_id",.integer⟩, ⟨"bin_step",.integer⟩,
  ⟨"input_is_base",.integer⟩, ⟨"min_reserve_base",.quantity⟩,
  ⟨"min_reserve_quote",.quantity⟩, ⟨"bin_liquidity_cap",.quantity⟩]⟩

def role : Kind → Option NoritoChecksum.Bytes
  | .quantity => some [5,2]
  | .integer => some [5,0]
  | _ => none

theorem layout : signature.good = true ∧ signature.root = CodeSwap.owner ++ ".quote_bin" ∧
    signature.params.map (fun p => role p.kind) = CodeBinTable.params.map some := by
  decide +kernel

def values (a : Arguments) : List Value :=
  [.quantity a.reserveBase,.quantity a.reserveQuote,.quantity a.amount,.integer a.feePips,
   .integer a.binId,.integer a.binStep,.integer a.inputIsBase,.quantity a.minBase,
   .quantity a.minQuote,.quantity a.cap]

def arguments : List Value → Option Arguments
  | [.quantity b,.quantity q,.quantity a,.integer fee,.integer id,.integer step,.integer dir,
     .quantity m,.quantity n,.quantity cap] => some ⟨b,q,a,fee,id,step,dir,m,n,cap⟩
  | _ => none

def attach (ps : List Param) (vs : List Value) : Fields :=
  List.zipWith (fun p v => (p.key,v.text)) ps vs

def read : List Param → Fields → Option (List Value)
  | [], [] => some []
  | p::ps, (k,s)::xs => do
    guard (k = p.key)
    return (← parse s p.kind) :: (← read ps xs)
  | _, _ => none

/-- The quantity bound applies to the mantissa before the expansion to
    scale 28. A whole number can therefore occupy more than 511 bits
    when expressed in the pool's smallest units. -/
def Sized : Value → Prop
  | .integer z => AssetNumber.Fits z
  | .quantity q => ∃ m d, AssetNumber.parts (AssetNumber.magnitude q) = some (m,d) ∧
      AssetNumber.Fits m ∧ d ≤ 28 ∧ (q : Int) = m * 10 ^ (28 - d)
  | v => parse v.text v.kind = some v

theorem sized (v : Value) : Sized v ↔ parse v.text v.kind = some v := by
  cases v with
  | integer z =>
    simp [Sized, Value.text, Value.kind, parse, AssetNumber.integer_exact]
  | quantity q =>
    simp [Sized, Value.text, Value.kind, parse, AssetNumber.quantity_decimal,
      AssetNumber.decimal_exact, AssetNumber.render]
  | _ => rfl

set_option exponentiation.threshold 512 in
theorem whole {m : Nat} (bound : m < 2^511) : Sized (.quantity (m * 10^28)) := by
  have parsed : parse m.repr .quantity = some (.quantity (m * 10^28)) := by
    rw [parse, AssetNumber.quantity_repr, ite_eq_left bound]
    rfl
  obtain ⟨kind,text⟩ := AssetValues.canonical parsed
  exact (sized _).mpr (by rw [kind,text]; exact parsed)

theorem readExact {ps : List Param} {xs : Fields} {vs : List Value} (ok : read ps xs = some vs) :
    xs = attach ps vs ∧ ∀ v ∈ vs, Sized v := by
  induction ps generalizing xs vs with
  | nil =>
    cases xs <;> cases ok
    exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    match xs with
    | [] => contradiction
    | (k,s)::tail =>
      by_cases eq : k = p.key
      · subst k
        simp only [read,guard,ite_true,pure_bind] at ok
        obtain ⟨v,got,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨ys,after,last⟩ := Option.bind_eq_some_iff.mp rest
        cases last
        obtain ⟨keys,small⟩ := ih after
        obtain ⟨kind,text⟩ := AssetValues.canonical got
        refine ⟨by simp [attach,keys,text],?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | mem
        · exact (sized _).mpr (by rw [kind,text]; exact got)
        · exact small _ mem
      · simp [read,guard,eq] at ok
        cases ok

theorem readBack (ps : List Param) (vs : List Value)
    (shape : vs.map Value.kind = ps.map Param.kind)
    (small : ∀ v ∈ vs, Sized v) : read ps (attach ps vs) = some vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp_all [attach,read]
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨kind,rest⟩ := List.cons.inj shape
      have got := (sized v).mp (small _ (List.mem_cons_self ..))
      rw [kind] at got
      have after := ih vs rest (fun w h => small w (List.mem_cons_of_mem _ h))
      change read (p::ps) ((p.key,v.text)::attach ps vs) = _
      simp [read,guard,got,after]

def fields (a : Arguments) := attach signature.params (values a)

def Fits (a : Arguments) := ∀ v ∈ values a, Sized v

def decode (xs : Fields) := (read signature.params xs).bind arguments

theorem exact {xs : Fields} {a : Arguments} :
    decode xs = some a ↔ Fits a ∧ xs = fields a := by
  constructor
  · intro ok
    obtain ⟨vs,h,got⟩ := Option.bind_eq_some_iff.mp ok
    have eq : vs = values a := by
      unfold arguments at got
      split at got <;> cases got
      rfl
    subst vs
    exact (readExact h).symm
  · rintro ⟨small,rfl⟩
    rw [decode,fields,readBack _ _ rfl small]
    rfl

theorem roundTrip {a : Arguments} (ok : Fits a) : decode (fields a) = some a := by
  exact CodeBinPayload.exact.mpr ⟨ok,rfl⟩

theorem unique {xs ys : Fields} {a b : Arguments}
    (left : decode xs = some a) (right : decode ys = some b) : xs = ys ↔ a = b := by
  constructor
  · intro h
    subst ys
    exact Option.some.inj (left.symm.trans right)
  · intro h
    subst b
    exact (CodeBinPayload.exact.mp left).2.trans (CodeBinPayload.exact.mp right).2.symm

def compact (raw : Option String) := (AssetPayload.read signature raw).bind decode

theorem compactExact {raw : Option String} {a : Arguments} :
    compact raw = some a ↔ Fits a ∧ AssetPayload.encode (fields a) = raw := by
  have safe : ∀ k ∈ signature.keys, ':' ∉ BodyCodec.quote k := by
    have ok := layout.1
    simp only [AssetABI.Signature.good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ok.2
  constructor
  · intro ok
    obtain ⟨xs,r,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨small,rfl⟩ := CodeBinPayload.exact.mp h
    exact ⟨small,((AssetPayload.read_iff safe).mp r).2⟩
  · rintro ⟨small,h⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,(AssetPayload.read_iff safe).mpr
      ⟨List.Perm.refl _,h⟩,roundTrip small⟩

def call (f : File) (e : Host) (xs : Fields) :=
  (decode xs).bind (CodeBinImage.run f e)

variable {f : File} {xs : Fields} {a : Arguments}

theorem refines (image : CodeBinBundle.Checked f) (e : Host) (ok : decode xs = some a) :
    call f e xs = RouteBinQuote.quoteBin (query e a) := by
  rw [call,ok,Option.bind_some,CodeBinImage.refines image]

theorem accepted (image : CodeBinBundle.Checked f) (e : Host) (paid : Nat) :
    call f e xs = some paid ↔ ∃ a, Fits a ∧ xs = fields a ∧
      RouteBinQuote.quoteBin (query e a) = some paid := by
  simp only [call,Option.bind_eq_some_iff,CodeBinPayload.exact,CodeBinImage.refines image,and_assoc]

def scales (e : Host) := (e.definition (e.field 14),e.definition (e.field 15))

/-- Only the two resolved asset definitions may affect the host side
    of a quote. The result includes every decoding and quote failure. -/
theorem independent (image : CodeBinBundle.Checked f) (environment : Privacy.Secrets → Host)
    (same : ∀ i j, scales (environment i) = scales (environment j)) (args : Fields) :
    ∀ i j, call f (environment i) args = call f (environment j) args := by
  intro i j
  cases h : decode args with
  | none => simp [call,h]
  | some a =>
    obtain ⟨base,quote⟩ := Prod.mk.inj (same i j)
    rw [refines image _ h, refines image _ h, query, query, base, quote]

end SoraSwap.CodeBinPayload

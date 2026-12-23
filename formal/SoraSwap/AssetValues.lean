/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetIntent
import SoraSwap.AssetNumber

/-!
Decode every parameter, including values that do not move principal.
Keep identifier literals distinct by type. Binding a literal to a ledger
index requires separate account and definition resolution.
-/
namespace SoraSwap.AssetValues
open AssetABI (Kind Param Signature)
open AssetPayload (Fields)

inductive Value where
  | quantity (units : Nat)
  | decimal (units : Int)
  | integer (number : Int)
  | account (literal : String)
  | asset (literal : String)
  | domain (literal : String)
  | name (literal : String)
  deriving DecidableEq, Repr

def Value.kind : Value → Kind
  | .quantity _ => .quantity
  | .decimal _ => .decimal
  | .integer _ => .integer
  | .account _ => .account
  | .asset _ => .asset
  | .domain _ => .domain
  | .name _ => .name

def Value.text : Value → String
  | .quantity q => AssetNumber.magnitude q
  | .decimal z => AssetNumber.render z
  | .integer i => i.repr
  | .account s | .asset s | .domain s | .name s => s

def parse (text : String) : Kind → Option Value
  | .quantity => (AssetNumber.quantity text).map Value.quantity
  | .decimal => (AssetNumber.decimal text).map Value.decimal
  | .integer => (AssetNumber.integer text).map Value.integer
  | .account => some (.account text)
  | .asset => some (.asset text)
  | .domain => some (.domain text)
  | .name => some (.name text)

theorem canonical {text : String} {kind : Kind} {v : Value} (ok : parse text kind = some v) :
    v.kind = kind ∧ v.text = text := by
  cases kind with
  | quantity =>
    obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact h
    exact ⟨rfl,eq⟩
  | decimal =>
    obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨rfl,(AssetNumber.decimal_exact.mp h).2⟩
  | integer =>
    obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨rfl,(AssetNumber.integer_exact.mp h).2⟩
  | _ => cases ok; exact ⟨rfl,rfl⟩

abbrev Values := List (String × Value)

def decode (args : Fields) : List Param → Option Values
  | [] => some []
  | p :: rest => do
    let s ← args.lookup p.key
    let v ← parse s p.kind
    let vs ← decode args rest
    return (p.key,v) :: vs

def schema (vs : Values) : List Param := vs.map fun x => ⟨x.1,x.2.kind⟩

variable {vs : Values} {params : List Param} {args : Fields}

theorem decoded (ok : decode args params = some vs) :
    schema vs = params ∧
      ∀ x ∈ vs, args.lookup x.1 = some x.2.text ∧ parse x.2.text x.2.kind = some x.2 := by
  induction params generalizing vs with
  | nil =>
    cases ok
    exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨s,got,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,read,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ys,after,last⟩ := Option.bind_eq_some_iff.mp tail
    cases last
    obtain ⟨sh,rest⟩ := ih after
    obtain ⟨kind,text⟩ := canonical read
    constructor
    · change (⟨p.key,v.kind⟩ : Param) :: schema ys = _
      rw [kind,sh]
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨by rw [show v.text = s from text]; exact got,by rw [kind,text]; exact read⟩
      · exact rest x h

theorem field {key : String} {v : Value} (ok : decode args params = some vs)
    (seen : vs.lookup key = some v) :
    (⟨key,v.kind⟩ : Param) ∈ params ∧ args.lookup key = some v.text ∧
      parse v.text v.kind = some v := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp seen
  have mem : (key,v) ∈ vs := by rw [eq]; simp
  obtain ⟨sh,all⟩ := decoded ok
  exact ⟨by rw [← sh]; exact List.mem_map.mpr ⟨_,mem,rfl⟩,all _ mem⟩

theorem quantity {key : String} {q : Nat} (ok : decode args params = some vs)
    (seen : vs.lookup key = some (.quantity q)) :
    (⟨key,.quantity⟩ : Param) ∈ params ∧ args.lookup key = some (AssetNumber.magnitude q) ∧
      ∃ scale, LedgerScale.AtScale scale q := by
  obtain ⟨mem,text,read⟩ := field ok seen
  obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  exact ⟨mem,text,AssetNumber.quantity_scale h⟩

theorem complete {entries : List AssetAccess.Entry} {sigs : List Signature} {t : AssetIntent.Ticket}
    {users : MultiSigner.Directory} {network : CanonicalRequest.Bytes}
    (cert : AssetABI.Complete entries sigs) (valid : AssetIntent.Valid network users sigs t)
    (ok : decode t.args t.signature.params = some vs) :
    schema vs = t.signature.params ∧ (vs.map Prod.fst).Nodup ∧
    (∀ x ∈ vs, (x.1,x.2.text) ∈ t.args) ∧
    (∀ x ∈ t.args, ∃ v, (x.1,v) ∈ vs ∧ v.text = x.2) := by
  obtain ⟨sh,all⟩ := decoded ok
  obtain ⟨distinct,safe⟩ := cert.safe _ valid.declared
  have keys : vs.map Prod.fst = t.signature.keys := by
    rw [Signature.keys,← sh,schema,List.map_map]
    rfl
  refine ⟨sh,keys.symm ▸ distinct,fun x mem =>
    (AssetPayload.lookup distinct safe valid.read).mp (all _ mem).1,?_⟩
  rintro ⟨k,s⟩ seen
  have belongs : k ∈ vs.map Prod.fst := by
    rw [keys]
    exact ((valid.payload cert).2.2.2.1 k).mp ⟨s,seen⟩
  obtain ⟨⟨_,v⟩,mem,rfl⟩ := List.mem_map.mp belongs
  exact ⟨v,mem,Option.some.inj ((all _ mem).1.symm.trans
    ((AssetPayload.lookup distinct safe valid.read).mpr seen))⟩

end SoraSwap.AssetValues

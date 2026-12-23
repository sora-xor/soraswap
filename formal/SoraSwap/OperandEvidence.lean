/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetOperands

/-!
For each named operand linked through a helper chain, identify the decoded
value at the parameter's ABI position. Signed fields are looked up by name
because their serialized order may differ from the declaration order.
The supplied identifier resolution can map several literals to one index.
-/
namespace SoraSwap.OperandEvidence
open AssetBinding (Binding)
open AssetABI (Param Signature)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetOperands (Operand Matched Link fields)
open AssetValues (Value Values decode parse)

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {vs : Values} {b c : Binding}
  {o p : Ledger.Op n} {slot other k text : String} {v w : Operand n}
  {i j : Nat} {x y : Value}

/-- Resolve the three ABI types that can occur as ledger operands. -/
def resolve (ρ : Resolution n) : Value → Option (Operand n)
  | .asset s => (ρ.asset s).map Operand.asset
  | .account s => (ρ.account s).map Operand.account
  | .quantity q => some (.quantity q)
  | _ => none

private theorem witnessed (ok : v.means ρ text) :
    ∃ x, parse text v.kind = some x ∧ resolve ρ x = some v := by
  cases v with
  | asset a => exact ⟨.asset text,rfl,by rw [resolve,show ρ.asset text = some a from ok]; rfl⟩
  | account a => exact ⟨.account text,rfl,by rw [resolve,show ρ.account text = some a from ok]; rfl⟩
  | quantity q =>
    have parsed : AssetNumber.quantity text = some q := ok.1
    exact ⟨.quantity q,by rw [Operand.kind,parse,parsed]; rfl,rfl⟩

theorem same_text (left : v.means ρ text) (right : w.means ρ text)
    (kind : v.kind = w.kind) : v = w := by
  obtain ⟨a,read,one⟩ := witnessed left
  obtain ⟨b,seen,two⟩ := witnessed right
  rw [kind,seen] at read
  cases Option.some.inj read
  exact Option.some.inj (one.symm.trans two)

/-- The ticket and helper chain can differ. Agreement on the one
    signed field and its kind suffices, even without ABI uniqueness. -/
theorem across {u : Ticket} (one : Matched ρ t b o) (two : Matched ρ u c p)
    (left : (slot,v) ∈ fields o) (first : Link t.signature b slot k)
    (right : (other,w) ∈ fields p) (second : Link u.signature c other k)
    (same : t.args.lookup k = u.args.lookup k) (kind : v.kind = w.kind) : v = w := by
  obtain ⟨_,s,read,a⟩ := one.parameters _ _ left _ first
  obtain ⟨_,text,seen,b⟩ := two.parameters _ _ right _ second
  cases Option.some.inj (read.symm.trans (same.trans seen))
  exact same_text a b kind

theorem agree_matched (one : Matched ρ t b o) (two : Matched ρ t c p)
    (left : (slot,v) ∈ fields o) (first : Link t.signature b slot k)
    (right : (other,w) ∈ fields p) (second : Link t.signature c other k)
    (kind : v.kind = w.kind) : v = w :=
  across one two left first right second rfl kind

structure Evidence (ρ : Resolution n) (t : Ticket) (vs : Values) (k : String)
    (v : Operand n) (i : Nat) (x : Value) : Prop where
  position : t.signature.params[i]? = some ⟨k,v.kind⟩
  entry : vs[i]? = some (k,x)
  lookup : vs.lookup k = some x
  signed : t.args.lookup k = some x.text
  kind : x.kind = v.kind
  parsed : parse x.text v.kind = some x
  meaning : v.means ρ x.text
  resolved : resolve ρ x = some v

theorem Evidence.quantity {q : Nat} (h : Evidence ρ t vs k (.quantity q) i x) :
    x = .quantity q ∧ t.args.lookup k = some (AssetNumber.magnitude q) ∧
    AssetNumber.quantity (AssetNumber.magnitude q) = some q ∧
    (∃ scale, LedgerScale.AtScale scale q) ∧
    AssetInstruction.Amount.get vs (.param k) = some q := by
  obtain ⟨read,canonical⟩ := h.meaning
  have eq : x = .quantity q := by
    have parsed := h.parsed
    rw [Operand.kind,parse,read] at parsed
    exact (Option.some.inj parsed).symm
  refine ⟨eq,h.signed.trans (congrArg some canonical.symm),by rw [canonical]; exact read,
    AssetNumber.quantity_scale read,?_⟩
  rw [AssetInstruction.Amount.get,h.lookup,eq]

theorem Evidence.asset {a : Ledger.Asset} (h : Evidence ρ t vs k (.asset a) i x) :
    x = .asset x.text ∧ ρ.asset x.text = some a ∧
    AssetInstruction.Asset.get ρ vs (.param k) = some a := by
  have eq : x = .asset x.text := (Option.some.inj h.parsed).symm
  refine ⟨eq,h.meaning,?_⟩
  rw [AssetInstruction.Asset.get,h.lookup,eq]
  exact h.meaning

theorem Evidence.account {a : Fin n} (h : Evidence ρ t vs k (.account a) i x) :
    x = .account x.text ∧ ρ.account x.text = some a ∧
    ∀ actor, AssetInstruction.Account.get ρ actor vs (.param k) = some a := by
  have eq : x = .account x.text := (Option.some.inj h.parsed).symm
  refine ⟨eq,h.meaning,?_⟩
  intro actor
  rw [AssetInstruction.Account.get,h.lookup,eq]
  exact h.meaning

theorem Evidence.key (h : Evidence ρ t vs k v i x) : t.signature.keys[i]? = some k := by
  rw [Signature.keys,List.getElem?_map,h.position]
  rfl

theorem Evidence.same (distinct : t.signature.keys.Nodup)
    (left : Evidence ρ t vs k v i x) (right : Evidence ρ t vs k w j y) :
    i = j ∧ x = y ∧ v = w := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp left.key
  have index := (List.Nodup.getElem?_inj bound distinct).mp (left.key.trans right.key.symm)
  have value := Option.some.inj (left.lookup.symm.trans right.lookup)
  subst y
  exact ⟨index,rfl,Option.some.inj (left.resolved.symm.trans right.resolved)⟩

private theorem lookup (distinct : (vs.map Prod.fst).Nodup) (mem : (k,x) ∈ vs) :
    vs.lookup k = some x := by
  cases result : vs.lookup k with
  | none =>
    have missing := List.lookup_eq_none_iff.mp result _ mem
    simp at missing
  | some y =>
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp result
    have found : (k,y) ∈ vs := by rw [eq]; simp
    have same := AssetABI.unique distinct found mem rfl
    exact congrArg (fun p => some p.2) same

structure Provenance (ρ : Resolution n) (t : Ticket) (vs : Values)
    (b : Binding) (o : Ledger.Op n) : Prop where
  matched : Matched ρ t b o
  decoded : decode t.args t.signature.params = some vs
  ordered : AssetValues.schema vs = t.signature.params
  distinct : t.signature.keys.Nodup
  unique : ∀ slot v, (slot,v) ∈ fields o → ∀ k, Link t.signature b slot k →
    ∃ i x, Evidence ρ t vs k v i x ∧
      ∀ j y, Evidence ρ t vs k v j y → j = i ∧ y = x

theorem sourced (decoded : decode t.args t.signature.params = some vs)
    (distinct : t.signature.keys.Nodup) (matched : Matched ρ t b o) :
    Provenance ρ t vs b o := by
  obtain ⟨shape,all⟩ := AssetValues.decoded decoded
  have keys : vs.map Prod.fst = t.signature.keys := by
    rw [Signature.keys,← shape,AssetValues.schema,List.map_map]
    rfl
  refine ⟨matched,decoded,shape,distinct,?_⟩
  intro slot v member k link
  obtain ⟨decl,text,read,meaning⟩ := matched.parameters _ _ member _ link
  obtain ⟨i,position⟩ := List.mem_iff_getElem?.mp decl
  have atIndex := position
  rw [← shape,AssetValues.schema,List.getElem?_map,Option.map_eq_some_iff] at atIndex
  obtain ⟨⟨key,x⟩,entry,eq⟩ := atIndex
  have name : key = k := congrArg Param.key eq
  have kind : x.kind = v.kind := congrArg Param.kind eq
  subst key
  have mem := List.mem_of_getElem? entry
  obtain ⟨signed,parsed⟩ := all _ mem
  have spelling : text = x.text := Option.some.inj (read.symm.trans signed)
  subst text
  change parse x.text x.kind = some x at parsed
  rw [kind] at parsed
  obtain ⟨y,seen,resolved⟩ := witnessed meaning
  cases Option.some.inj (parsed.symm.trans seen)
  have h : Evidence ρ t vs k v i x :=
    ⟨position,entry,lookup (keys.symm ▸ distinct) mem,signed,kind,parsed,meaning,resolved⟩
  refine ⟨i,x,h,?_⟩
  intro j y other
  have same := Evidence.same distinct other h
  exact ⟨same.1,same.2.1⟩

theorem agree (one : Provenance ρ t vs b o) (two : Provenance ρ t vs c p)
    (left : (slot,v) ∈ fields o) (first : Link t.signature b slot k)
    (right : (other,w) ∈ fields p) (second : Link t.signature c other k) : v = w := by
  obtain ⟨_,_,a,_⟩ := one.unique _ _ left _ first
  obtain ⟨_,_,z,_⟩ := two.unique _ _ right _ second
  exact (Evidence.same one.distinct a z).2.2

end SoraSwap.OperandEvidence

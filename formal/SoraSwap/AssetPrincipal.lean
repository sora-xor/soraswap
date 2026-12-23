/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetOperands
import SoraSwap.AssetChoice
import SoraSwap.MapRead

/-! Resolve every principal field from a signed argument, the signer,
    the contract configuration or a map read. Fail closed on an uncovered
    expression. Operation indices distinguish repeated sites in one request. -/
namespace SoraSwap.AssetPrincipal
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetOperands (Operand fields slots reference rootAuthority)
open AssetIntent (Ticket)
open AssetABI (Kind Signature)
open AssetInstruction (Resolution)

inductive Source where
  | argument (name : String) (ty : Kind)
  | signer
  | scalar (f : Frame) (s : AssetState.Source)
  | choice (f : Frame) (c : AssetChoice.Choice)
  | mapped (f : Frame) (r : AssetMaps.Rule)
  deriving DecidableEq

def Source.kind : Source → Kind
  | .argument _ ty => ty
  | .signer => .account
  | .scalar _ s => s.kind
  | .choice _ _ => .asset
  | .mapped _ r => r.result

def select (sig : Signature) (b : Binding) (slot : String) : Option Source := do
  if let some k := reference sig b slot then
    let p ← sig.params.find? fun p => decide (p.key = k)
    return .argument k p.kind
  if rootAuthority b slot then return .signer
  if let some (f,s) := AssetState.select b slot then return .scalar f s
  if let some (f,c) := AssetChoice.select b slot then return .choice f c
  let (f,r) ← MapRead.select b slot
  return .mapped f r

/-- The selected source has a witness in the reviewed projection. -/
def Origin (sig : Signature) (b : Binding) (slot : String) : Source → Prop
  | .argument name kind => AssetOperands.Link sig b slot name ∧
      (⟨name,kind⟩ : AssetABI.Param) ∈ sig.params
  | .signer => AssetOperands.FromAuthority b slot
  | .scalar f s => AssetFrame.locate b slot = some f ∧ AssetState.classify f = some s
  | .choice f c => AssetFrame.locate b slot = some f ∧ AssetChoice.classify f = some c
  | .mapped f r => MapRead.select b slot = some (f,r)

theorem origin {sig : Signature} {b : Binding} {slot : String} {src : Source}
    (ok : select sig b slot = some src) : Origin sig b slot src := by
  unfold select at ok
  split at ok
  · rename_i k hit
    obtain ⟨⟨key,ty⟩,mem,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have matchesKey := List.find?_some mem
    have same : key = k := of_decide_eq_true matchesKey
    subst key
    exact And.intro (AssetOperands.reference_iff.mp hit) (List.mem_of_find?_eq_some mem)
  · split at ok
    · rename_i hit
      cases ok
      exact AssetOperands.rootAuthority_iff.mp hit
    · split at ok
      · rename_i hit
        cases ok
        exact AssetState.selected hit
      · split at ok
        · rename_i hit
          cases ok
          simp only [AssetChoice.select,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
          obtain ⟨_,found,_,seen,eq⟩ := hit
          cases eq
          exact And.intro found seen
        · obtain ⟨⟨f,r⟩,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
          cases eq
          exact hit

variable {n : Nat}

def operand : Sum (Fin n) Ledger.Asset → Operand n
  | .inl i => .account i
  | .inr a => .asset a

def read (ρ : Resolution n) (t : Ticket) (i : Nat) : Source → Option (Operand n)
  | .argument k .asset => ((t.args.lookup k).bind ρ.asset).map .asset
  | .argument k .account => ((t.args.lookup k).bind ρ.account).map .account
  | .argument _ _ => none
  | .signer => ((t.fields "authority").bind ρ.account).map .account
  | .scalar f s => (AssetState.read ρ t f s).map operand
  | .choice f c => (AssetChoice.read ρ t f c).map .asset
  | .mapped f r => (MapRead.evaluate ρ t f r i).map operand

def check (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (o : Ledger.Op n) : Bool :=
  (fields o).all fun x =>
    if x.2.kind = .quantity then true
    else (select t.signature b x.1).any fun src =>
      decide (src.kind = x.2.kind ∧ read ρ t i src = some x.2)

def Bound (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (o : Ledger.Op n) : Prop :=
  ∀ slot v, (slot,v) ∈ fields o → v.kind ≠ .quantity →
    ∃ src, select t.signature b slot = some src ∧ src.kind = v.kind ∧ read ρ t i src = some v

variable {ρ : Resolution n} {t : Ticket} {b : Binding} {i : Nat} {o : Ledger.Op n}
  {slot : String} {v : Operand n} {src : Source}

theorem check_iff : check ρ t b i o = true ↔ Bound ρ t b i o := by
  rw [check,List.all_eq_true]
  constructor
  · intro pass slot v mem kind
    have seen := pass _ mem
    simpa only [kind,↓reduceIte,Option.any_eq_true,decide_eq_true_eq] using seen
  · rintro bound ⟨slot,v⟩ mem
    by_cases kind : v.kind = .quantity
    · simp only [kind,↓reduceIte]
    · simpa only [kind,↓reduceIte,Option.any_eq_true,decide_eq_true_eq] using bound slot v mem kind

theorem Bound.value (ok : Bound ρ t b i o) (mem : (slot,v) ∈ fields o)
    (kind : v.kind ≠ .quantity) (chosen : select t.signature b slot = some src) :
    read ρ t i src = some v := by
  obtain ⟨_,eq,_,hit⟩ := ok _ _ mem kind
  cases Option.some.inj (eq.symm.trans chosen)
  exact hit

theorem Bound.unique {p : Ledger.Op n} {w : Operand n}
    (left : Bound ρ t b i o) (right : Bound ρ t b i p)
    (one : (slot,v) ∈ fields o) (two : (slot,w) ∈ fields p)
    (k : v.kind ≠ .quantity) (l : w.kind ≠ .quantity) : v = w := by
  obtain ⟨_,chosen,_,hit⟩ := left _ _ one k
  exact Option.some.inj (hit.symm.trans (right.value two l chosen))

theorem rejected (mem : (slot,v) ∈ fields o) (kind : v.kind ≠ .quantity)
    (wrong : (select t.signature b slot).bind (read ρ t i) ≠ some v) :
    check ρ t b i o = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨_,chosen,_,hit⟩ := check_iff.mp pass _ _ mem kind
  exact wrong (Option.bind_eq_some_iff.mpr ⟨_,chosen,hit⟩)

theorem Bound.scalar {f : Frame} {s : AssetState.Source}
    (ok : Bound ρ t b i o) (mem : (slot,v) ∈ fields o) (kind : v.kind ≠ .quantity)
    (chosen : select t.signature b slot = some (.scalar f s)) :
    ∃ x, AssetState.Reads ρ t f s x ∧ operand x = v := by
  have hit := ok.value mem kind chosen
  simpa only [read,Option.map_eq_some_iff,AssetState.read_iff] using hit

theorem Bound.mapped {f : Frame} {r : AssetMaps.Rule}
    (ok : Bound ρ t b i o) (mem : (slot,v) ∈ fields o) (kind : v.kind ≠ .quantity)
    (chosen : select t.signature b slot = some (.mapped f r)) :
    ∃ p, MapRead.value ρ t b slot i = some (some p) ∧ operand p = v := by
  have rule : MapRead.select b slot = some (f,r) := origin chosen
  obtain ⟨p,hit,eq⟩ := Option.map_eq_some_iff.mp (ok.value mem kind chosen)
  exact ⟨p,by rw [MapRead.value,rule,Option.map_some]; exact congrArg some hit,eq⟩

theorem Bound.asset (ok : Bound ρ t b i o) :
    ∃ src, select t.signature b "asset_definition" = some src ∧ src.kind = .asset ∧
      read ρ t i src = some (.asset o.asset) :=
  ok _ (.asset o.asset) List.mem_cons_self (by intro h; contradiction)

theorem Bound.account (ok : Bound ρ t b i o)
    (present : (slot,.account) ∈ slots (AssetTrace.kind o.action)) :
    ∃ src index, select t.signature b slot = some src ∧ src.kind = .account ∧
      read ρ t i src = some (.account index) ∧ (slot,.account index) ∈ fields o := by
  rw [← AssetOperands.schema] at present
  obtain ⟨⟨s,x⟩,mem,eq⟩ := List.mem_map.mp present
  obtain ⟨rfl,ty⟩ := Prod.mk.inj eq
  cases x with
  | account index =>
    obtain ⟨src,chosen,k,hit⟩ := ok _ _ mem (by intro h; contradiction)
    exact ⟨src,index,chosen,k,hit,mem⟩
  | _ => contradiction

end SoraSwap.AssetPrincipal

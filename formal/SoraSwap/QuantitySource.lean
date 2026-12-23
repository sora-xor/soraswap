/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityFact

/-! Keep entry, nonempty statement and original effect positions separate.
The independent plan is keyed by the authenticated signer and request.
Authority and purpose digests carried by an effect cannot issue that plan. -/
namespace SoraSwap.QuantitySource
open StateRoot (Bytes Word)
open QuantityFact (Fact Grant)
open MultiSigner (Call)

structure Route where
  lane : Bytes
  dataspace : Bytes
  deriving DecidableEq

structure Commitments where
  slot : Nat
  permissionRoot : Bytes
  transactions : Bytes
  deriving DecidableEq

structure Statement where
  index : Nat
  roots : Commitments
  digest : Bytes
  effects : List (Fact Bytes)

structure Entry where
  index : Nat
  identity : Bytes
  route : Route
  statement : Option Statement

def Entry.effects (x : Entry) := (x.statement.map Statement.effects).getD []

structure Plan where
  route : Route
  roots : Option Commitments
  grants : List Grant
  registrationHeader : Option Word
  lifecycleOrdinals : List Nat

abbrev Directory := Nat → CanonicalRequest.Request → Option Plan

def approved {n : Nat} (d : Directory) (x : Call n) :=
  x.tag.bind fun (k,req) => d k req.val

def matchesPlan (p : Plan) (e : Entry) :=
  decide (p.route = e.route ∧ p.roots = e.statement.map Statement.roots ∧
    e.effects.map Fact.grant = p.grants ∧ p.lifecycleOrdinals.Pairwise (· < ·))

def leaves (es : List Entry) := es.filterMap Entry.statement

def complete (es : List Entry) :=
  decide ((es.map Entry.identity).Nodup ∧ es.map Entry.index = List.range es.length ∧
    (leaves es).map Statement.index = List.range (leaves es).length) &&
    (leaves es).all (fun l => !l.effects.isEmpty &&
      decide (l.effects.map Fact.ordinal = List.range l.effects.length))

structure Exact (es : List Entry) : Prop where
  unique : (es.map Entry.identity).Nodup
  position : ∀ (i : Nat) (e : Entry), es[i]? = some e → e.index = i
  statement : ∀ (j : Nat) (x : Statement), (leaves es)[j]? = some x → x.index = j ∧ x.effects ≠ [] ∧
    ∀ (k : Nat) (y : Fact Bytes), x.effects[k]? = some y → y.ordinal = k

variable {es : List Entry} {e : Entry} {p : Plan}

theorem numbered {α : Type} {xs : List α} {f : α → Nat}
    (same : xs.map f = List.range xs.length)
    (i : Nat) (x : α) (hit : xs[i]? = some x) : f x = i := by
  have h := congrArg (fun a => a[i]?) same
  have size := (List.getElem?_eq_some_iff.mp hit).choose
  have bound : i < (List.range xs.length).length := by simpa
  simpa only [List.getElem?_map,hit,Option.map_some,List.getElem?_eq_getElem bound,
    List.getElem_range,Option.some.injEq] using h

theorem checked (ok : complete es = true) : Exact es := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨unique,entries,positions⟩,order⟩ := ok
  refine ⟨unique,numbered entries,?_⟩
  intro j x hit
  obtain ⟨active,ordinals⟩ := order x (List.mem_of_getElem? hit)
  exact ⟨numbered positions j x hit,active,numbered ordinals⟩

theorem approvedGrant (ok : matchesPlan p e = true) {j : Nat} {x : Fact Bytes}
    (hit : e.effects[j]? = some x) :
    p.route = e.route ∧ p.roots = e.statement.map Statement.roots ∧
      p.grants[j]? = some x.grant := by
  obtain ⟨route,roots,grants,_⟩ := of_decide_eq_true ok
  exact ⟨route,roots,by rw [← grants,List.getElem?_map,hit]; rfl⟩

theorem atEntry {i : Nat} {l : List Entry} {tail : List Entry}
    (ok : Exact es) (split : es = l ++ e :: tail) {x : Statement}
    (has : e.statement = some x) {y : Fact Bytes} (hit : e.effects[i]? = some y) :
    e.index = l.length ∧ x.index = (leaves l).length ∧ y.ordinal = i := by
  have atCall : es[l.length]? = some e := by simp [split]
  have atLeaf : (leaves es)[(leaves l).length]? = some x := by
    simp [leaves,split,has]
  obtain ⟨idx,_,ord⟩ := ok.statement _ _ atLeaf
  exact ⟨ok.position _ _ atCall,idx,ord i y (by simpa [Entry.effects,has] using hit)⟩

end SoraSwap.QuantitySource

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeSeparation

/-! One independent policy per signer and request. Policy inputs contain
the ordinary instruction arguments. No authority or authorization context
digest is taken from an observed tape to form the expected permissions. -/
namespace SoraSwap.PurposePlan
open StateRoot (Word)
open QuantitySource (Entry)
open MultiSigner (Call)
open CanonicalRequest (Request)
open PurposeFrames (Instruction)
open PurposeGroup (permissions)

structure Policy where
  route : QuantitySource.Route
  roots : Option QuantitySource.Commitments
  instructions : List Instruction
  header : Option Word
  ordinals : List Nat

def Policy.authorities (p : Policy) : QuantityAuthority.Policy :=
  ⟨p.route,p.roots,permissions p.instructions,p.header,p.ordinals⟩

abbrev Rules := Nat → Request → Option Policy

def authorities (d : Rules) : QuantityAuthority.Rules :=
  fun k req => (d k req).map Policy.authorities

def plans (d : Rules) := QuantityAuthority.plans (authorities d)

variable {n : Nat}

def lookup (d : Rules) (x : Call n) :=
  x.tag.bind fun (k,req) => d k req.val

def aligned (d : Rules) : List (Call n) → List Entry → Bool
  | [],[] => true
  | x :: bs,e :: es =>
    match lookup d x with
    | none => false
    | some p =>
      PurposeGroup.check p.instructions e.effects && aligned d bs es
  | _,_ => false

variable {d : Rules} {bs : List (Call n)} {es : List Entry} {i : Nat}
  {x : Call n} {e : Entry} {p : Policy} {k : Nat} {req : Request}

theorem select (ok : d k req = some p) :
    plans d k req = some p.authorities.plan := by
  simp [plans,QuantityAuthority.plans,authorities,ok]

theorem position (ok : aligned d bs es = true) (hit : bs[i]? = some x)
    (source : es[i]? = some e) :
    ∃ p, lookup d x = some p ∧ PurposeGroup.check p.instructions e.effects = true := by
  induction bs generalizing es i with
  | nil => simp at hit
  | cons a rest ih =>
    cases es with
    | nil => contradiction
    | cons y tail =>
      rw [aligned] at ok
      split at ok <;> try contradiction
      obtain ⟨group,more⟩ := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero =>
        cases Option.some.inj hit
        cases Option.some.inj source
        exact ⟨_,by assumption,group⟩
      | succ i => exact ih more hit source

theorem matchesPlan (ok : PurposeGroup.check p.instructions e.effects = true)
    (route : p.route = e.route) (roots : p.roots = e.statement.map QuantitySource.Statement.roots)
    (ordinals : p.ordinals.Pairwise (· < ·)) :
    QuantitySource.matchesPlan p.authorities.plan e = true := by
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  apply decide_eq_true
  refine ⟨route,roots,?_,ordinals⟩
  change e.effects.map QuantityFact.Fact.grant =
    (permissions p.instructions).map QuantityAuthority.grant
  rw [PurposeGroup.grants,same,List.map_map]
  rfl

theorem policy (ok : aligned d bs es = true) (hit : bs[i]? = some x)
    (source : es[i]? = some e) {q : CanonicalRequest.Accepted} (tag : x.tag = some (k,q)) :
    ∃ p, d k q.val = some p ∧ plans d k q.val = some p.authorities.plan ∧
      PurposeGroup.check p.instructions e.effects = true := by
  obtain ⟨policy,first,group⟩ := position ok hit source
  have found : d k q.val = some policy := by simpa only [lookup,tag,Option.bind_some] using first
  exact ⟨policy,found,select found,group⟩

end SoraSwap.PurposePlan

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOrigin
import SoraSwap.CodeIsolation

/-!
Keep source expression evaluation separate from the executable selection
and publication. The only expression-specific premises concern incoming
registers or memory. Interpret named state and context operations uniformly.
-/
namespace SoraSwap.CodeDelivery
open CodeCatalog (Card Place)
open CodeOrigin (term stop input Selected)
open CodeImage (File)
open CodePolicy (number)
open CodeSelection (Algebra eval prepare)
open CodePublish (Primitives Verified State Delivered words run frame inputs)

variable {α β : Type} {f : File} {c : Card}

def values (c : Card) (a : Algebra α) := (input c).map (eval a)

def expected (c : Card) (zero : β) (source : String → β) :=
  c.terms.map source ++ if c.op = .transfer then [zero] else []

def outside : Place → Bool
  | .authority | .subject | .state .. => false
  | _ => true

def residual (c : Card) := c.args.filter fun arg => outside arg.2

structure Reads (f : File) (a : Algebra α) (view : α → β) (source : String → β) : Prop where
  authority : view a.authority = source "context::authority()"
  subject : view a.subject = source "context::seiyaku_subject()"
  state : ∀ key k schema, CodeOrigin.Scalar f key k schema →
    view (a.load (a.unpack (a.literal schema) (a.read (a.literal k))) 8) = source key

def Opening (c : Card) (a : Algebra α) (view : α → β) (source : String → β) :=
  ∀ pair ∈ residual c, view (eval a (term pair.2)) = source pair.1

def Sale (c : Card) (p : Primitives α) (view : α → β) (source : String → β) :=
  c.op = .register →
    view (p.literal 99) = source "\"SALE\"" ∧
    view (p.number 29) = source "NumericSpec::fractional(28)" ∧
    view (p.number 1) = source "Mintable::Once"

def Preserves (c : Card) (a : Algebra α) (p : Primitives α) (view : α → β) :=
  ∀ i v, (values c a)[i]? = some v → view (p.publish i v) = view v

def release (f : File) (c : Card) (a : Algebra α) (p : Primitives α) := do
  let r ← prepare f a (stop c) c.count
  run p r (words f c.pc (number c.op))

def observe (f : File) (c : Card) (a : Algebra α) (p : Primitives α) (view : α → β) :=
  (release f c a p).map fun s => (frame (number c.op) s.reg).map view

variable {a : Algebra α} {p : Primitives α} {view : α → β} {source : String → β}

theorem expression (select : Selected f c) (env : Reads f a view source)
    (prior : Opening c a view source) (pair : String × Place) (mem : pair ∈ c.args) :
    view (eval a (term pair.2)) = source pair.1 := by
  have name := select.names pair mem
  rcases pair with ⟨key,place⟩
  cases place with
  | authority => rw [CodeOrigin.authority name rfl]; exact env.authority
  | subject => rw [CodeOrigin.subject name rfl]; exact env.subject
  | state k s => exact env.state _ k s (CodeOrigin.state name rfl)
  | _ => exact prior _ (List.mem_filter.mpr ⟨mem,rfl⟩)

theorem ordered (select : Selected f c) (env : Reads f a view source)
    (prior : Opening c a view source) :
    (values c a).map view =
      (c.args.map Prod.fst).map source ++ if c.op = .transfer then [view a.zero] else [] := by
  have equal : ((CodeOrigin.variables c).map (eval a)).map view =
      (c.args.map Prod.fst).map source := by
    simp only [CodeOrigin.variables,List.map_map,Function.comp_def]
    exact List.map_congr_left (expression select env prior)
  unfold values input
  split <;> simp [equal,eval]

theorem original (select : Selected f c) (env : Reads f a view source)
    (prior : Opening c a view source) (sale : Sale c p view source) {r : Nat → α}
    (got : inputs (number c.op) r = values c a) :
    (CodePublish.original (number c.op) p r).map view = expected c (view a.zero) source := by
  have eq := ordered select env prior
  rw [← got] at eq
  cases h : c.op with
  | register =>
    obtain ⟨name,spec,mint⟩ := sale h
    simp [inputs,h,number] at eq
    have len : c.args.length = 2 := by simpa using congrArg List.length eq.symm
    unfold expected Card.terms
    generalize c.args = xs at *
    match xs with
    | [u,v] =>
      simp [h,CodePublish.original,number,name,spec,mint] at *
      exact ⟨eq.1,eq.2⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
  | transfer | burn | mint =>
    simpa [expected,Card.terms,h,number,CodePublish.original,inputs] using eq

structure Complete (f : File) (c : Card) : Prop where
  selection : Selected f c
  publication : Verified f c.pc (number c.op)

theorem exact (ok : Complete f c) (a : Algebra α) (p : Primitives α) :
    ∃ s, release f c a p = some s ∧ s.log = values c a ∧
    ∀ (β : Type) (view : α → β) (source : String → β), Reads f a view source →
      Opening c a view source → Sale c p view source → Preserves c a p view →
      (frame (number c.op) s.reg).map view = expected c (view a.zero) source := by
  obtain ⟨r,prepared,got⟩ := ok.selection.operands _ a
  obtain ⟨s,ran,out⟩ := ok.publication.execute _ p r
  have same := out.order.trans got
  refine ⟨s,by simp [release,prepared,ran],same,?_⟩
  intro γ interpretation ρ env prior sale keep
  rw [out.preserves _ interpretation (by rw [same]; exact keep)]
  exact original ok.selection env prior sale got

theorem delivered (ok : Complete f c) (env : Reads f a view source)
    (prior : Opening c a view source) (sale : Sale c p view source) (keep : Preserves c a p view) :
    observe f c a p view = some (expected c (view a.zero) source) := by
  obtain ⟨s,ran,_,proved⟩ := exact ok a p
  rw [observe,ran,Option.map_some,proved _ view source env prior sale keep]

end SoraSwap.CodeDelivery

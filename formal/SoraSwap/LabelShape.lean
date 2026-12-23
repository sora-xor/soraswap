/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateLabels
import SoraSwap.LabelProjection

/-!
Exact observations of a labelled summary. The visible structure records
the route of each release, missing payment tags and the decision bit.
Sequential dictionary numbers additionally reveal every equality between
positions, including repetitions in the separately listed allowances.
This is a statement about the projected data, with no secrecy assumption
on message digests or guarantee for the underlying storage.
-/
namespace SoraSwap.LabelShape

open SharedStream (Observation Payment Summary)
open LabelProjection (Atom Code Image Notice Charge atoms reads fields project notice charge)
open PrivateLabels (Pattern code add labels)

inductive Kind where
  | exposure
  | release (browser : Bool)
  deriving DecidableEq, Repr

structure Shape where
  observations : List Kind
  payments : List Bool
  passed : Bool
  deriving DecidableEq, Repr

def kind : Observation → Kind
  | .exposure _ => .exposure
  | .release _ _ r => .release r.isSome

def shape (s : Summary) : Shape :=
  ⟨s.observations.map kind,s.payments.map Option.isSome,s.passed⟩

def variant : Notice → Kind
  | .exposure _ => .exposure
  | .release _ _ r => .release r.isSome

def publicShape (z : Image) : Shape :=
  ⟨z.observations.map variant,z.payments.map Option.isSome,z.passed⟩

def ids : Notice → List Nat
  | .exposure k => [k]
  | .release k m r => k :: m :: r.toList

def paid : Option Charge → List Nat
  | none => []
  | some x => [x.key,x.request,x.message]

def numbers (z : Image) : List Nat :=
  z.observations.flatMap ids ++ z.payments.flatMap paid

variable {f g : Code} {s t : Summary} {qs rs left right : List Atom}

theorem projected_shape (f : Code) (s : Summary) : publicShape (project f s) = shape s := by
  have route : variant ∘ notice f = kind := by
    funext x
    cases x <;> simp [notice,kind,variant]
  have tag : Option.isSome ∘ charge f = Option.isSome := by
    funext x
    cases x <;> rfl
  simp only [publicShape,shape,project,List.map_map,route,tag]

theorem projected_numbers (f : Code) (s : Summary) : numbers (project f s) = (atoms s).map f := by
  have obs (x : Observation) : ids (notice f x) = (reads x).map f := by
    cases x with
    | exposure => rfl
    | release _ _ r => cases r <;> rfl
  have pay (x : Option Payment) : paid (charge f x) = (fields x).map f := by
    cases x <;> rfl
  simp only [numbers,project,List.flatMap_map,atoms,List.map_append,List.map_flatMap,obs,pay]

private theorem split {α β : Type} (mark : α → β) (read : α → List Nat)
    (size : ∀ a b, mark a = mark b → (read a).length = (read b).length)
    (identify : ∀ a b, mark a = mark b → read a = read b → a = b)
    {xs ys : List α} {u v : List Nat} (tags : xs.map mark = ys.map mark)
    (stream : xs.flatMap read ++ u = ys.flatMap read ++ v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,stream⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨route,rest⟩ := List.cons.inj tags
      simp only [List.flatMap_cons,List.append_assoc] at stream
      obtain ⟨vals,tail⟩ := List.append_inj stream (size _ _ route)
      obtain ⟨same,eq⟩ := ih rest tail
      exact ⟨by rw [identify _ _ route vals,same],eq⟩

private theorem notice_size (a b : Notice) (same : variant a = variant b) :
    (ids a).length = (ids b).length := by
  cases a <;> cases b <;> simp [variant,ids] at same ⊢
  rename_i k m x j n y
  cases x <;> cases y <;> simp_all

private theorem notice_exact (a b : Notice) (same : variant a = variant b)
    (sameIds : ids a = ids b) : a = b := by
  cases a <;> cases b <;> simp [variant,ids] at same sameIds ⊢
  · exact sameIds
  · rename_i k m x j n y
    cases x <;> cases y <;> simp_all

private theorem payment_size (a b : Option Charge) (same : a.isSome = b.isSome) :
    (paid a).length = (paid b).length := by
  cases a <;> cases b <;> simp [paid] at same ⊢

private theorem payment_exact (a b : Option Charge) (same : a.isSome = b.isSome)
    (sameIds : paid a = paid b) : a = b := by
  cases a <;> cases b <;> simp [paid] at same sameIds ⊢
  rename_i x y
  cases x
  cases y
  rw [Charge.mk.injEq]
  exact sameIds

theorem image_iff {a b : Image} {u v : List Nat} :
    (a,u) = (b,v) ↔ publicShape a = publicShape b ∧ numbers a ++ u = numbers b ++ v := by
  constructor
  · intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl,rfl⟩
  · rintro ⟨same,values⟩
    obtain ⟨obs,tag,ok⟩ := Shape.mk.inj same
    rw [numbers,numbers,List.append_assoc,List.append_assoc] at values
    obtain ⟨first,rest⟩ := split variant ids notice_size notice_exact obs values
    obtain ⟨second,last⟩ := split Option.isSome paid payment_size payment_exact tag rest
    cases a
    cases b
    congr

theorem project_extra_iff :
    (project f s,qs.map f) = (project g t,rs.map g) ↔
      shape s = shape t ∧ (atoms s ++ qs).map f = (atoms t ++ rs).map g := by
  rw [image_iff,projected_shape,projected_shape,projected_numbers,projected_numbers,
    List.map_append,List.map_append]

theorem project_iff :
    project f s = project g t ↔ shape s = shape t ∧ (atoms s).map f = (atoms t).map g := by
  simpa using project_extra_iff (s := s) (t := t) (f := f) (g := g) (qs := []) (rs := [])

/-- Issue numbers after processing an arbitrary earlier sequence. -/
def after (prior : List Atom) (s : Summary) (qs : List Atom) : Image × List Nat :=
  let f := code (add [] (prior ++ (atoms s ++ qs)))
  (project f s,qs.map f)

def view (s : Summary) (qs : List Atom) : Image × List Nat := after [] s qs

theorem view_iff :
    view s qs = view t rs ↔ shape s = shape t ∧ Pattern (atoms s ++ qs) (atoms t ++ rs) := by
  rw [view,view,after,after]
  simp only [List.nil_append,project_extra_iff]
  exact and_congr_right fun _ => PrivateLabels.labels_iff

theorem partial_iff :
    after left s qs = after right t rs ↔
      shape s = shape t ∧ PrivateLabels.release (add [] left) (atoms s ++ qs) =
        PrivateLabels.release (add [] right) (atoms t ++ rs) := by
  simp only [after,project_extra_iff,PrivateLabels.add_append,PrivateLabels.release]

/-- A prior transcript fixes the meaning of already issued numbers.
    The two histories need only agree on their earlier equality pattern. -/
theorem prior_iff (same : Pattern left right) :
    after left s qs = after right t rs ↔
      shape s = shape t ∧ Pattern (left ++ (atoms s ++ qs)) (right ++ (atoms t ++ rs)) := by
  have eq : PrivateLabels.release [] left = PrivateLabels.release [] right :=
    PrivateLabels.labels_iff.mpr same
  rw [partial_iff,← PrivateLabels.labels_iff,labels,labels,PrivateLabels.release_append [] left,
    PrivateLabels.release_append [] right,eq,List.append_cancel_left_eq]

theorem history_iff :
    (labels left,after left s qs) = (labels right,after right t rs) ↔
      shape s = shape t ∧ left.length = right.length ∧
      Pattern (left ++ (atoms s ++ qs)) (right ++ (atoms t ++ rs)) := by
  rw [Prod.mk.injEq,PrivateLabels.labels_iff]
  constructor
  · rintro ⟨same,h⟩
    obtain ⟨eq,pattern⟩ := (prior_iff same).mp h
    exact ⟨eq,same.1,pattern⟩
  · rintro ⟨eq,size,pattern⟩
    have prior : Pattern left right := by
      have all := PrivateLabels.labels_iff.mpr pattern
      simp only [labels,PrivateLabels.release_append] at all
      exact PrivateLabels.labels_iff.mp (List.append_inj_left all
        (by rw [labels,labels,PrivateLabels.length,PrivateLabels.length,size]))
    exact ⟨prior,(prior_iff prior).mpr ⟨eq,pattern⟩⟩

/-- Once every atom has a number, processing an arbitrary suffix has
    no effect on either part of the projected output. -/
theorem stable_view (book later : List Atom) (known : atoms s ++ qs ⊆ book) :
    (project (code (add book later)) s,qs.map (code (add book later))) =
      (project (code book) s,qs.map (code book)) := by
  apply project_extra_iff.mpr
  exact ⟨rfl,List.map_congr_left fun _ h => PrivateLabels.stable _ _ (known h)⟩

theorem issued (known : atoms s ++ qs ⊆ left) :
    after left s qs = (project (code (add [] left)) s,qs.map (code (add [] left))) := by
  have covers : atoms s ++ qs ⊆ add [] left :=
    fun _ h => PrivateLabels.member.mpr (Or.inr (known h))
  simp only [after,PrivateLabels.add_append [] left]
  exact stable_view _ _ covers

/-- A merged summary can list the same values in a different order than
    their first use. The histories used for numbering are explicit. -/
theorem issued_iff (same : Pattern left right)
    (seen : atoms s ++ qs ⊆ left) (known : atoms t ++ rs ⊆ right) :
    (project (code (add [] left)) s,qs.map (code (add [] left))) =
      (project (code (add [] right)) t,rs.map (code (add [] right))) ↔
      shape s = shape t ∧ Pattern (left ++ (atoms s ++ qs)) (right ++ (atoms t ++ rs)) := by
  rw [← issued seen,← issued known,prior_iff same]

theorem fresh_iff :
    (project (code (add [] (atoms s ++ qs))) s,qs.map (code (add [] (atoms s ++ qs)))) =
      (project (code (add [] (atoms t ++ rs))) t,rs.map (code (add [] (atoms t ++ rs)))) ↔
      shape s = shape t ∧ Pattern (atoms s ++ qs) (atoms t ++ rs) :=
  view_iff

theorem rename (f : Atom → Atom) (inj : ∀ a b, f a = f b → a = b)
    (prefixes : right = left.map f) (structureEq : shape s = shape t)
    (correspond : atoms t ++ rs = (atoms s ++ qs).map f) :
    after left s qs = after right t rs := by
  have same (xs : List Atom) : Pattern xs (xs.map f) :=
    PrivateLabels.labels_iff.mp (PrivateLabels.labels_rename _ inj xs).symm
  rw [prefixes,prior_iff (same _),correspond,← List.map_append]
  exact ⟨structureEq,same _⟩

end SoraSwap.LabelShape

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedStream

/-!
The cross-interval check only needs equality on a finite set of values.
Keep identifiers for public keys, requests and messages in separate
domains. The labels need only be exact on the actual inputs to a check.
-/
namespace SoraSwap.LabelProjection

open SharedStream (Observation Payment Summary)
open CanonicalRequest (Bytes Request)
open SigningBoundary (Seed)

inductive Atom where
  | key (k : Seed)
  | message (m : Bytes)
  | request (r : Request)
  deriving DecidableEq

abbrev Code := Atom → Nat

inductive Notice where
  | exposure (key : Nat)
  | release (key message : Nat) (browser : Option Nat)
  deriving DecidableEq, Repr

structure Charge where
  key : Nat
  request : Nat
  message : Nat
  deriving DecidableEq, Repr

structure Image where
  observations : List Notice
  payments : List (Option Charge)
  passed : Bool
  deriving DecidableEq, Repr

def notice (f : Code) : Observation → Notice
  | .exposure k => .exposure (f (.key k))
  | .release k m r => .release (f (.key k)) (f (.message m)) (r.map fun q => f (.request q))

def charge (f : Code) (p : Option Payment) : Option Charge :=
  p.map fun x => ⟨f (.key x.key),f (.request x.request),f (.message x.message)⟩

def project (f : Code) (s : Summary) : Image :=
  ⟨s.observations.map (notice f),s.payments.map (charge f),s.passed⟩

def reads : Observation → List Atom
  | .exposure k => [.key k]
  | .release k m r => .key k :: .message m :: (r.map Atom.request).toList

def fields : Option Payment → List Atom
  | none => []
  | some x => [.key x.key,.request x.request,.message x.message]

def atoms (s : Summary) := s.observations.flatMap reads ++ s.payments.flatMap fields

def Exact (f : Code) (xs : List Atom) :=
  ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y

def Collision (f : Code) (xs : List Atom) :=
  ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ f x = f y

variable {f g : Code} {xs ys : List Atom} {s t : Summary}
  {a b : Observation} {p q : Option Payment}

theorem exact_iff : Exact f xs ↔ ¬ Collision f xs := by
  simp only [Exact,Collision,not_exists,not_and]
  grind

theorem Exact.sub (ok : Exact f xs) (inc : ys ⊆ xs) : Exact f ys :=
  fun _ a _ b => ok _ (inc a) _ (inc b)

theorem Exact.eq (ok : Exact f xs) {x y : Atom} (l : x ∈ xs) (r : y ∈ xs) :
    f x = f y ↔ x = y :=
  ⟨ok x l y r,congrArg f⟩

theorem observe_mem (mem : a ∈ s.observations) : reads a ⊆ atoms s :=
  fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,mem,h⟩)

theorem pay_mem (mem : p ∈ s.payments) : fields p ⊆ atoms s :=
  fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,mem,h⟩)

theorem included {w : Summary} (obs : ∀ a ∈ w.observations, reads a ⊆ xs)
    (pay : ∀ p ∈ w.payments, fields p ⊆ xs) : atoms w ⊆ xs := by
  intro x hx
  rcases List.mem_append.mp hx with seen | paid
  · obtain ⟨a,mem,hit⟩ := List.mem_flatMap.mp seen
    exact obs a mem hit
  · obtain ⟨p,mem,hit⟩ := List.mem_flatMap.mp paid
    exact pay p mem hit

theorem merge_atoms (s t : Summary) : atoms (SharedStream.merge s t) ⊆ atoms s ++ atoms t := by
  apply included
  · intro a mem x hit
    rcases SharedStream.member.mp mem with l | r
    · exact List.mem_append_left _ (observe_mem l hit)
    · exact List.mem_append_right _ (observe_mem r hit)
  · intro p mem x hit
    rcases List.mem_append.mp mem with l | r
    · exact List.mem_append_left _ (pay_mem l hit)
    · exact List.mem_append_right _ (pay_mem r hit)

theorem notice_eq (ok : Exact f xs) (l : reads a ⊆ xs) (r : reads b ⊆ xs) :
    notice f a = notice f b ↔ a = b := by
  cases a <;> cases b <;> try simp only [notice,reduceCtorEq]
  · simp only [Notice.exposure.injEq,Observation.exposure.injEq,
      ok.eq (l List.mem_cons_self) (r List.mem_cons_self),Atom.key.injEq]
  · rename_i k m u j n v
    have keys := ok.eq (l List.mem_cons_self) (r List.mem_cons_self)
    have messages := ok.eq (l (List.mem_cons_of_mem _ List.mem_cons_self))
      (r (List.mem_cons_of_mem _ List.mem_cons_self))
    cases u <;> cases v <;> simp [keys,messages]
    rename_i x y
    exact fun _ _ => by
      rw [ok.eq (l (show Atom.request x ∈ _ by simp [reads]))
        (r (show Atom.request y ∈ _ by simp [reads])),Atom.request.injEq]

def safe (p : Charge) : Notice → Bool
  | .exposure k => decide (k ≠ p.key)
  | .release k m r =>
      if k = p.key ∧ m = p.message then decide (r = some p.request) else true

def guard (ys : List Notice) (p : Option Charge) :=
  p.any fun x => ys.all (safe x)

def request (p : Option Charge) := p.map fun x => (x.key,x.request)
def message (p : Option Charge) := p.map fun x => (x.key,x.message)

def compatible (a b : Image) :=
  a.payments.all (guard b.observations) && b.payments.all (guard a.observations) &&
  a.payments.all (fun p => b.payments.all fun q => decide (request p ≠ request q)) &&
  a.payments.all (fun p => b.payments.all fun q => decide (message p ≠ message q))

def merge (a b : Image) : Image :=
  ⟨a.observations ++ b.observations.filter (fun y => decide (y ∉ a.observations)),
   a.payments ++ b.payments,a.passed && b.passed && compatible a b⟩

theorem safe_eq {x : Payment} (ok : Exact f xs) (left : fields (some x) ⊆ xs)
    (right : reads a ⊆ xs) :
    safe ⟨f (.key x.key),f (.request x.request),f (.message x.message)⟩ (notice f a) =
      SharedStream.safe x a := by
  cases a with
  | exposure k =>
    have key := ok.eq (right List.mem_cons_self) (left List.mem_cons_self)
    simp [notice,safe,SharedStream.safe,key,ne_eq]
  | release k m r =>
    have key := ok.eq (right List.mem_cons_self) (left List.mem_cons_self)
    have msg := ok.eq (right (List.mem_cons_of_mem _ List.mem_cons_self))
      (left (show Atom.message x.message ∈ fields (some x) by simp [fields]))
    cases r with
    | none => simp [notice,safe,SharedStream.safe,key,msg]
    | some q =>
      have req := ok.eq (right (show Atom.request q ∈ _ by simp [reads]))
        (left (show Atom.request x.request ∈ _ by simp [fields]))
      simp [notice,safe,SharedStream.safe,key,msg,req]

theorem pairs (ok : Exact f xs) (l : fields p ⊆ xs) (r : fields q ⊆ xs) :
    (request (charge f p) = request (charge f q) ↔ SharedStream.request p = SharedStream.request q) ∧
    (message (charge f p) = message (charge f q) ↔ SharedStream.message p = SharedStream.message q) := by
  cases p <;> cases q <;>
    simp only [charge,request,message,SharedStream.request,SharedStream.message,Option.map_none,
      Option.map_some,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] <;> try simp
  rename_i x y
  have key := ok.eq (l List.mem_cons_self) (r List.mem_cons_self)
  have req := ok.eq (l (show Atom.request x.request ∈ _ by simp [fields]))
    (r (show Atom.request y.request ∈ _ by simp [fields]))
  have msg := ok.eq (l (show Atom.message x.message ∈ _ by simp [fields]))
    (r (show Atom.message y.message ∈ _ by simp [fields]))
  simp [key,req,msg]

theorem guarded (ok : Exact f xs) (l : fields p ⊆ xs) (r : atoms s ⊆ xs) :
    guard (project f s).observations (charge f p) = SharedStream.guard s.observations p := by
  cases p with
  | none => rfl
  | some x =>
    simp only [guard,project,charge,Option.map_some,Option.any_some,List.all_map,
      SharedStream.guard]
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    refine forall_congr' fun a => forall_congr' fun mem => ?_
    exact iff_of_eq (congrArg (· = true) (safe_eq ok l (List.Subset.trans (observe_mem mem) r)))

private theorem check_side (ok : Exact f xs) (l : atoms s ⊆ xs) (r : atoms t ⊆ xs) :
    (project f s).payments.all (guard (project f t).observations) =
      s.payments.all (SharedStream.guard t.observations) := by
  change (s.payments.map _).all _ = _
  rw [List.all_map,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  refine forall_congr' fun p => forall_congr' fun mem => ?_
  exact iff_of_eq (congrArg (· = true) (guarded ok (List.Subset.trans (pay_mem mem) l) r))

theorem cross (ok : Exact f (atoms s ++ atoms t)) :
    compatible (project f s) (project f t) = SharedStream.compatible s t := by
  have l : atoms s ⊆ atoms s ++ atoms t := List.subset_append_left ..
  have r : atoms t ⊆ atoms s ++ atoms t := List.subset_append_right ..
  rw [compatible,SharedStream.compatible,check_side ok l r,check_side ok r l]
  change (_ && _ && (s.payments.map (charge f)).all
      (fun p => (t.payments.map (charge f)).all fun q => decide (request p ≠ request q)) &&
      (s.payments.map (charge f)).all
      (fun p => (t.payments.map (charge f)).all fun q => decide (message p ≠ message q))) =
    (_ && _ && s.payments.all (fun p => t.payments.all fun q =>
       decide (SharedStream.request p ≠ SharedStream.request q)) &&
      s.payments.all (fun p => t.payments.all fun q =>
       decide (SharedStream.message p ≠ SharedStream.message q)))
  simp only [List.all_map,Function.comp_def]
  have join {a b c d : Bool} (h : a = b) (j : c = d) : (a && c) = (b && d) := by rw [h,j]
  refine join (join rfl ?_) ?_
  all_goals
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true,decide_eq_true_eq,ne_eq]
    refine forall_congr' fun p => forall_congr' fun hp =>
      forall_congr' fun q => forall_congr' fun hq => ?_
    have both := pairs ok (List.Subset.trans (pay_mem hp) l) (List.Subset.trans (pay_mem hq) r)
    first | exact not_congr both.1 | exact not_congr both.2

theorem union_map (ok : Exact f (atoms s ++ atoms t)) :
    (SharedStream.union s.observations t.observations).map (notice f) =
      (project f s).observations ++ (project f t).observations.filter
        (fun y => decide (y ∉ (project f s).observations)) := by
  simp only [SharedStream.union,List.map_append,project,List.filter_map]
  apply congrArg (_ ++ ·)
  apply congrArg (List.map _)
  apply List.filter_congr
  intro a ha
  have ha' : reads a ⊆ atoms s ++ atoms t :=
    List.Subset.trans (observe_mem ha) (List.subset_append_right ..)
  have eq : notice f a ∈ s.observations.map (notice f) ↔ a ∈ s.observations := by
    constructor
    · intro mem
      obtain ⟨b,hb,equal⟩ := List.mem_map.mp mem
      have hb' := List.Subset.trans (observe_mem hb) (List.subset_append_left _ (atoms t))
      exact (notice_eq ok hb' ha').mp equal ▸ hb
    exact List.mem_map_of_mem
  simp only [Function.comp_apply,eq]

theorem merge_eq (ok : Exact f (atoms s ++ atoms t)) :
    merge (project f s) (project f t) = project f (SharedStream.merge s t) := by
  rw [merge,cross ok]
  simp only [project,SharedStream.merge,SharedStream.check,union_map ok,List.map_append]

theorem noticed (same : ∀ x ∈ reads a, f x = g x) : notice f a = notice g a := by
  cases a with
  | exposure k => exact congrArg Notice.exposure (same _ List.mem_cons_self)
  | release k m r =>
    have key := same _ List.mem_cons_self
    have msg := same _ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases r with
    | none => simp [notice,key,msg]
    | some q =>
      have req := same (.request q) (by simp [reads])
      simp [notice,key,msg,req]

theorem charged (same : ∀ x ∈ fields p, f x = g x) : charge f p = charge g p := by
  cases p with
  | none => rfl
  | some x =>
    have key := same (.key x.key) (by simp [fields])
    have msg := same (.message x.message) (by simp [fields])
    have req := same (.request x.request) (by simp [fields])
    simp [charge,key,msg,req]

theorem stable (same : ∀ x ∈ atoms s, f x = g x) : project f s = project g s := by
  have obs : s.observations.map (notice f) = s.observations.map (notice g) :=
    List.map_congr_left fun _ mem => noticed fun _ hit => same _ (observe_mem mem hit)
  have pay : s.payments.map (charge f) = s.payments.map (charge g) :=
    List.map_congr_left fun _ mem => charged fun _ hit => same _ (pay_mem mem hit)
  rw [project,project,obs,pay]

theorem conflict (different :
    compatible (project f s) (project f t) ≠ SharedStream.compatible s t) :
    Collision f (atoms s ++ atoms t) := by
  apply Classical.byContradiction
  exact fun h => different (cross (exact_iff.mpr h))

end SoraSwap.LabelProjection

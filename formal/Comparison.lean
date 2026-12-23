/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Kotodama

/-!
Propositional reuse for Kotodama bytecode comparisons. Interpret every
Boolean variable of the template as the proposition at its corresponding
concrete node. The correspondence is a syntactic condition on two node
tables. It is not inferred from Rust execution. Neither injectivity nor
independence of the concrete predicates is required.
-/
namespace SoraSwap.Comparison

open Kotodama

/-- A referenced node is live in the template and precedes its parent
    in both node tables. A shared Boolean variable names one concrete
    proposition everywhere it occurs. -/
structure Mapping where
  node : Nat → Nat
  atom : Nat → Nat
  live : Nat → Prop

def Mapping.child (m : Mapping) (i j : Nat) : Prop :=
  m.live j ∧ j < i ∧ m.node j < m.node i

/-- Preserve connectives. Canonical ordering can reverse an equivalence.
    An atom may stand for a predicate of any complexity. -/
def Mapping.shape (m : Mapping) (i : Nat) (concrete : Node) : Node → Prop
  | .bool k => m.node i = m.atom k
  | .tt => concrete = .tt
  | .ff => concrete = .ff
  | .not a => m.child i a ∧ concrete = .not (m.node a)
  | .and xs => (∀ a ∈ xs, m.child i a) ∧ concrete = .and (xs.map m.node)
  | .or xs => (∀ a ∈ xs, m.child i a) ∧ concrete = .or (xs.map m.node)
  | .iff a b => m.child i a ∧ m.child i b ∧
      (concrete = .iff (m.node a) (m.node b) ∨ concrete = .iff (m.node b) (m.node a))
  | _ => False

structure InstanceOf (m : Mapping) (small full : Obligation) : Prop where
  shapes : ∀ i, m.live i → m.shape i (full.nodes.get (m.node i)) (small.nodes.get i)
  premises : ∀ a ∈ small.assumptions, m.live a ∧ m.node a ∈ full.assumptions
  goal : m.live small.goal ∧ m.node small.goal = full.goal

variable {m : Mapping} {small full : Obligation}

noncomputable def interpret (m : Mapping) (full : Obligation) (M : Model) (ρ : Env) : Model :=
  { M with bool := fun k => (sem M full.nodes.get (m.atom k)).prop ρ }

/-- The propositional shell has the same truth value in the induced
    model, even if the concrete atoms depend on the environment. -/
theorem meaning (instanceOf : InstanceOf m small full) (M : Model) (ρ : Env)
    (i : Nat) (live : m.live i) :
    (sem (interpret m full M ρ) small.nodes.get i).prop ρ ↔
    (sem M full.nodes.get (m.node i)).prop ρ := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have child (j : Nat) (ok : m.child i j) :
        (semBelow (interpret m full M ρ) small.nodes.get i j).prop ρ ↔
        (semBelow M full.nodes.get (m.node i) (m.node j)).prop ρ := by
      rw [semBelow_lt _ _ ok.2.1, semBelow_lt _ _ ok.2.2]
      exact ih j ok.2.1 ok.1
    have h := instanceOf.shapes i live
    rw [sem_eq (interpret m full M ρ)]
    cases n : small.nodes.get i <;> simp only [n, Mapping.shape] at h <;> try contradiction
    case bool k =>
      change (sem M full.nodes.get (m.atom k)).prop ρ ↔ _
      rw [h]
    case tt => rw [sem_eq, h, Node.sem, Node.sem]
    case ff => rw [sem_eq, h, Node.sem, Node.sem]
    case not a =>
      rw [sem_eq M, h.2]
      exact not_congr (child a h.1)
    case and xs =>
      rw [sem_eq M, h.2]
      simp only [Node.sem, List.forall_mem_map]
      exact forall_congr' fun j => forall_congr' fun mem => child j (h.1 j mem)
    case or xs =>
      rw [sem_eq M, h.2]
      simp only [Node.sem]
      constructor
      · rintro ⟨j, mem, ok⟩
        exact ⟨m.node j, List.mem_map_of_mem mem, (child j (h.1 j mem)).mp ok⟩
      · rintro ⟨k, mem, ok⟩
        obtain ⟨j, seen, rfl⟩ := List.mem_map.mp mem
        exact ⟨j, seen, (child j (h.1 j seen)).mpr ok⟩
    case iff a b =>
      have same := iff_congr (child a h.1) (child b h.2.1)
      rw [sem_eq M]
      rcases h.2.2 with forward | reverse
      · rw [forward]
        exact same
      · rw [reverse]
        exact same.trans iff_comm

/-- A proof with fewer premises suffices for the full path if each
    retained premise has a concrete occurrence on that path. -/
theorem instantiate (sub : InstanceOf m small full) (checked : Valid small) : Valid full := by
  intro M ρ facts
  have proof := checked (interpret m full M ρ) ρ fun a member =>
    (meaning sub M ρ a (sub.premises a member).1).mpr (facts _ (sub.premises a member).2)
  have goal := (meaning sub M ρ _ sub.goal.1).mp proof
  rwa [sub.goal.2] at goal

theorem replay (sub : InstanceOf m small full) (certificate : Kotodama.Certificate)
    (accepted : check small certificate = true) : Valid full :=
  instantiate sub (check_sound small certificate accepted)

/-! Independent replay batches for large bytecode certificates.
    Each fragment is an entire exported theorem and its annotations, or
    a prefix with no theorems. The correspondence of exported text with
    these obligations and the recognition of boundaries are assumed. -/
namespace Batches

structure Claim where
  obligation : Obligation
  certificate : Kotodama.Certificate

structure Fragment where
  bytes : List UInt8
  claims : List Claim

/-- Flush only before the next complete fragment. The last pending group
    is always submitted, even when smaller than the target. -/
def group (target used : Nat) (pending : List Fragment) :
    List Fragment → List (List Fragment)
  | [] => [pending]
  | piece :: more =>
    if used > 0 ∧ used ≥ target then
      pending :: group target piece.bytes.length [piece] more
    else
      group target (used + piece.bytes.length) (pending ++ [piece]) more

theorem partition (target used : Nat) (pending pieces : List Fragment) :
    (group target used pending pieces).flatten = pending ++ pieces := by
  induction pieces generalizing pending used with
  | nil => simp [group]
  | cons piece more ih =>
    rw [group]
    split <;> simp [ih]

def bodies (pieces : List Fragment) := pieces.flatMap Fragment.bytes

theorem exact_bytes (target : Nat) (pieces : List Fragment) :
    (group target 0 [] pieces).flatMap bodies = bodies pieces := by
  have h := partition target 0 [] pieces
  rw [List.nil_append] at h
  have join (gs : List (List Fragment)) : gs.flatMap bodies = bodies gs.flatten := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons,ih,List.flatten_cons]
      exact (List.flatMap_append ..).symm
  rw [join,h]

noncomputable def accepts (pieces : List Fragment) :=
  pieces.all fun p => p.claims.all fun c => check c.obligation c.certificate

theorem accepts_iff (target : Nat) (pieces : List Fragment) :
    (group target 0 [] pieces).all accepts = true ↔ accepts pieces = true := by
  have h := partition target 0 [] pieces
  rw [List.nil_append] at h
  generalize hg : group target 0 [] pieces = gs
  rw [hg] at h
  rw [← h]
  simp only [accepts,List.all_eq_true,List.mem_flatten]
  grind

/-- A failure anywhere rejects the aggregate. For every successful
    aggregate recover the original claim, including concrete uses of
    a shared propositional theorem. -/
theorem sound {target : Nat} {pieces : List Fragment}
    (pass : (group target 0 [] pieces).all accepts = true)
    {piece : Fragment} (present : piece ∈ pieces)
    {claim : Claim} (included : claim ∈ piece.claims) :
    Valid claim.obligation ∧ ∀ map concrete,
      InstanceOf map claim.obligation concrete → Valid concrete := by
  have all := (accepts_iff ..).mp pass
  simp only [accepts,List.all_eq_true] at all
  have proved := check_sound _ _ (all _ present _ included)
  exact ⟨proved,fun _ _ sub => instantiate sub proved⟩

end Batches

/-! One template used by the cover lifecycle comparison. The guard
    and the two bounds can be any concrete propositions. -/
namespace Guarded

def claim (guard lo hi : Node) (premises : List Nat) : Obligation :=
  ⟨.node 3 (.node 1 (.leaf guard) (.node 2 (.leaf (.not 0)) (.leaf lo)))
     (.node 4 (.leaf hi) (.node 5 (.leaf (.and [2, 3])) (.leaf (.or [1, 4])))),
    6, premises, 4⟩

def template := claim (.bool 0) (.bool 1) (.bool 2) [5, 0]

def proof : Kotodama.Certificate :=
  ⟨.leaf .tt, [], .leaf 0, .leaf .trivial, 8, .leaf [], .leaf .none, 3,
    .split' 0 (.hyp 0) (.split' 2 (.hyp 5) (.split 3 .goal (.hyp 5)))⟩

def mapping : Mapping :=
  ⟨id, fun k => if k = 0 then 0 else k + 1, fun i => i < 6⟩

theorem apply_bounds (guard lo hi : Node) (facts : List Nat)
    (rule : 5 ∈ facts) (enabled : 0 ∈ facts) :
    Valid (claim guard lo hi facts) := by
  apply replay (m := mapping) (small := template) _ proof (by decide +kernel)
  constructor
  · intro i hi'
    change i < 6 at hi'
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Mapping.shape, Mapping.child, mapping, claim, template, Tree.get] <;> rfl
  · intro a hit
    change a ∈ [5, 0] at hit
    simp at hit
    rcases hit with rfl|rfl
    · exact ⟨show 5 < 6 by decide, rule⟩
    · exact ⟨show 0 < 6 by decide, enabled⟩
  · exact ⟨show 4 < 6 by decide, rfl⟩

theorem missing_guard : check { template with assumptions := [5] } proof = false := by
  decide +kernel

end Guarded

/-!
### Shortened implications for paired failure paths

The full context contains the two actual prefixes and the failed test.
The checker can prove a stronger implication using fewer premises. For
a joined path, a selected fact can also be a conjunct of an original
premise. Keep that original premise in the shortened context.

This models node selection on a common table. The Rust search, the
construction of each table and the association of formulas with program
paths remain external.
-/
namespace Grouped

structure Pair where
  bytecode : List Nat
  source : List Nat
  failed : Nat

def Pair.expand (p : Pair) : List Nat :=
  (p.bytecode ++ p.source).eraseDups ++ [p.failed]

def Pair.localFacts (p : Pair) (facts : List Nat) : Prop :=
  ∀ i ∈ facts, i ∈ p.bytecode ∨ i ∈ p.source ∨ i = p.failed

variable {p : Pair} {o : Obligation} {T : Tree Node} {parts : List Nat}
  {x y : Nat}

theorem Pair.mem_expand : x ∈ p.expand ↔
    x ∈ p.bytecode ∨ x ∈ p.source ∨ x = p.failed := by
  simp [Pair.expand, List.mem_eraseDups, or_assoc]

/-- Sorting, removing duplicates and retaining fewer facts are all safe
    when each asserted premise occurs in the current pair. -/
theorem Pair.weaken (here : p.localFacts o.assumptions) (valid : Valid o) :
    Valid {o with assumptions := p.expand} :=
  fun M ρ all => valid M ρ fun i mem => all i (mem_expand.mpr (here i mem))

/-- Combine template reuse with the prefix check on the concrete obligation. -/
theorem Pair.replay (here : p.localFacts o.assumptions)
    (sub : InstanceOf m small o) (cert : Certificate) (accepted : check small cert = true) :
    Valid {o with assumptions := p.expand} :=
  Pair.weaken here (Comparison.replay sub cert accepted)

/-- Retain an outer premise if it directly supplies a required fact. -/
noncomputable def mentions (T : Tree Node) (outer i : Nat) : Bool :=
  outer == i || match T.get outer with
    | .and xs => xs.contains i
    | _ => false

noncomputable def Pair.select (p : Pair) (T : Tree Node) (wanted : List Nat) : List Nat :=
  p.expand.filter fun outer => wanted.any (mentions T outer)

/-- A shared index can suggest candidate facts. Require a witness for
    every one of them on these two prefixes or the failed test. -/
def Pair.covers (p : Pair) (T : Tree Node) (wanted : List Nat) : Prop :=
  ∀ i ∈ wanted, ∃ outer ∈ p.expand, mentions T outer i = true

theorem Pair.local_select (p : Pair) (T : Tree Node) (wanted : List Nat) :
    p.localFacts (p.select T wanted) :=
  fun _ hit => mem_expand.mp (List.mem_filter.mp hit).1

private theorem mentioned {M : Model} {d : Nat → Sem} {ρ : Env}
    (fit : Fits M T d) (found : mentions T x y = true)
    (holds : (d x).prop ρ) : (d y).prop ρ := by
  rw [mentions, Bool.or_eq_true, beq_iff_eq] at found
  rcases found with rfl | child
  · exact holds
  rw [fit x] at holds
  cases n : T.get x <;> simp [n] at child
  rw [n] at holds
  exact holds y child

/-- If the chosen facts entail the goal, both the actual shortened
    context and the full pair entail it. No fact from an unrelated path
    can witness coverage. -/
theorem Pair.selection (ordered : o.nodes.ordered 0 = true)
    (here : p.covers o.nodes o.assumptions) (valid : Valid o) :
    Valid {o with assumptions := p.select o.nodes o.assumptions} ∧
    Valid {o with assumptions := p.expand} := by
  suffices h : Valid {o with assumptions := p.select o.nodes o.assumptions} from
    ⟨h, Pair.weaken (o := {o with assumptions := p.select o.nodes o.assumptions})
      (p.local_select _ _) h⟩
  intro M ρ facts
  apply valid M ρ
  intro i hit
  obtain ⟨outer, mem, found⟩ := here i hit
  exact mentioned (fits_sem M ordered) found
    (facts outer (List.mem_filter.mpr ⟨mem, List.any_eq_true.mpr ⟨i, hit, found⟩⟩))

/-- A complement can cancel a negation or exchange the truth constants. -/
def Opposite (T : Tree Node) (x y : Nat) : Prop :=
  T.get x = .not y ∨ T.get y = .not x ∨
  (T.get x = .ff ∧ T.get y = .tt) ∨ (T.get x = .tt ∧ T.get y = .ff)

/-- A denial can exclude one alternative directly or exclude it as a
    member of a disjunction. Retain the ID of the whole denial. -/
def Excluded (o : Obligation) (part : Nat) : Prop :=
  ∃ guard ∈ o.assumptions, Opposite o.nodes guard part ∨
    ∃ group xs, o.nodes.get guard = .not group ∧ o.nodes.get group = .or xs ∧ part ∈ xs

def Clause (o : Obligation) (parts : List Nat) : Prop :=
  ∃ i ∈ o.assumptions, o.nodes.get i = .or parts

variable {M : Model} {d : Nat → Sem} {ρ : Env}

private theorem conflict (fit : Fits M T d) (opposite : Opposite T x y)
    (hx : (d x).prop ρ) (hy : (d y).prop ρ) : False := by
  rcases opposite with h | h | ⟨h, _⟩ | ⟨_, h⟩
  · rw [fit x, h] at hx
    exact hx hy
  · rw [fit y, h] at hy
    exact hy hx
  · rw [fit x, h] at hx
    exact hx
  · rw [fit y, h] at hy
    exact hy

/-- A failed test can also contradict a prefix fact directly. -/
theorem direct (ordered : o.nodes.ordered 0 = true)
    (opposite : Opposite o.nodes x y) (yes : x ∈ o.assumptions) (no : y ∈ o.assumptions) :
    Valid o := by
  intro M ρ facts
  exact False.elim (conflict (fits_sem M ordered) opposite (facts x yes) (facts y no))

private theorem viable (fit : Fits M o.nodes d)
    (facts : ∀ i ∈ o.assumptions, (d i).prop ρ) (clause : Clause o parts) :
    ∃ i ∈ parts, (d i).prop ρ ∧ ¬ Excluded o i := by
  obtain ⟨c, mem, shape⟩ := clause
  have holds := facts c mem
  rw [fit c, shape] at holds
  obtain ⟨i, hit, yes⟩ := holds
  refine ⟨i, hit, yes, ?_⟩
  rintro ⟨guard, seen, direct | ⟨group, xs, neg, disj, contains⟩⟩
  · exact conflict fit direct (facts guard seen) yes
  have no := facts guard seen
  rw [fit guard, neg] at no
  apply no
  rw [fit group, disj]
  exact ⟨i, contains, yes⟩

/-- A positive clause forces its remaining alternative. The failure
    case excludes every alternative, including the successful test, so
    the same rule proves any comparison goal for that impossible pair. -/
theorem resolve (ordered : o.nodes.ordered 0 = true) (clause : Clause o parts)
    (covered : ∀ i ∈ parts, i = o.goal ∨ Excluded o i) : Valid o := by
  intro M ρ facts
  obtain ⟨i, hit, yes, alive⟩ := viable (fits_sem M ordered) facts clause
  rwa [← (covered i hit).resolve_right alive]

/-- Contradictory paired prefixes with individually or jointly denied
    alternatives. The clause, any guards and the failed test can be
    supplied on either side, including by a single conjunctive premise. -/
theorem impossible_pair (ordered : o.nodes.ordered 0 = true)
    (here : p.covers o.nodes o.assumptions) (clause : Clause o parts)
    (covered : ∀ i ∈ parts, Excluded o i) :
    Valid {o with assumptions := p.select o.nodes o.assumptions} ∧
    Valid {o with assumptions := p.expand} :=
  Pair.selection ordered here (resolve ordered clause fun i hit => .inr (covered i hit))

/-- A return join can leave a guard in each of two clauses. If the
    guards are complementary, both clauses cannot avoid the goal. -/
theorem branches {other : List Nat} (ordered : o.nodes.ordered 0 = true)
    (opposite : Opposite o.nodes x y) (left : Clause o parts) (right : Clause o other)
    (first : ∀ i ∈ parts, i = o.goal ∨ i = x ∨ Excluded o i)
    (second : ∀ i ∈ other, i = o.goal ∨ i = y ∨ Excluded o i) : Valid o := by
  intro M ρ facts
  have fit := fits_sem M ordered
  obtain ⟨i, hi, yes, alive⟩ := viable fit facts left
  obtain ⟨j, hj, also, live⟩ := viable fit facts right
  rcases first i hi with goal | guard | excluded
  · rwa [← goal]
  · rcases second j hj with goal | otherGuard | excluded
    · rwa [← goal]
    · exact False.elim (conflict fit opposite (guard ▸ yes) (otherGuard ▸ also))
    · exact False.elim (live excluded)
  · exact False.elim (alive excluded)

/-! Four alternatives on one source clause. Nodes 5, 6 and 8 are
    ¬(a ∨ b), ¬c and ¬ok. Node 10 contains both of the first two guards
    and node 11 is an unrelated premise. -/
namespace Example

def claim : Obligation :=
  ⟨.node 4
      (.node 2 (.node 1 (.leaf (.bool 0)) (.leaf (.bool 1)))
        (.node 3 (.leaf (.bool 2)) (.leaf (.bool 3))))
      (.node 8
        (.node 6 (.node 5 (.leaf (.or [0, 1])) (.leaf (.not 4)))
          (.node 7 (.leaf (.not 2)) (.leaf (.or [0, 1, 2, 3]))))
        (.node 10 (.node 9 (.leaf (.not 3)) (.leaf .ff))
          (.node 11 (.leaf (.and [5, 6])) (.leaf .tt)))),
    12, [7, 5, 6, 8], 9⟩

def certificate : Certificate :=
  ⟨.leaf .tt, [], .leaf 0, .leaf .trivial, 8, .leaf [], .leaf .none, 4,
    .split 0 (.hyp 5) (.split 1 (.hyp 5) (.split 2 (.hyp 6) (.split 3 (.hyp 8) (.hyp 7))))⟩

/-- A concrete certificate uses the same original guard for two alternatives. -/
theorem checked : check claim certificate = true := by decide +kernel

theorem any_placement (here : p.localFacts claim.assumptions) :
    Valid {claim with assumptions := p.expand} :=
  Pair.weaken here (check_sound _ _ checked)

def joined : Pair := ⟨[11, 7], [10, 11], 8⟩

theorem joined_pair :
    joined.select claim.nodes claim.assumptions = [7, 10, 8] ∧
    Valid {claim with assumptions := joined.select claim.nodes claim.assumptions} ∧
    Valid {claim with assumptions := joined.expand} := by
  refine ⟨by decide +kernel, impossible_pair (o := claim) (parts := [0, 1, 2, 3])
    (by decide +kernel) ?_ ⟨7, by decide, rfl⟩ ?_⟩
  · intro i hit
    change i ∈ [7, 5, 6, 8] at hit
    simp at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨10, by decide, rfl⟩
    · exact ⟨10, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
  · intro i hit
    simp at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact ⟨5, by decide, .inr ⟨4, [0, 1], rfl, rfl, by decide⟩⟩
    · exact ⟨5, by decide, .inr ⟨4, [0, 1], rfl, rfl, by decide⟩⟩
    · exact ⟨6, by decide, .inl (.inl rfl)⟩
    · exact ⟨8, by decide, .inl (.inl rfl)⟩

/-- Without the joint denial, a true `a` satisfies all remaining
    premises. Even a proof for the larger path cannot justify this one. -/
def missing : Pair := ⟨[11, 7], [6, 11], 8⟩

theorem missing_guard : ¬ Valid {claim with assumptions := missing.expand} := by
  intro valid
  let witness : Model := {Kotodama.Examples.model with bool := fun k => k = 0}
  refine valid witness .zero ?_
  intro i hit
  change i ∈ [11, 7, 6, 8] at hit
  simp at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact True.intro
  · exact ⟨0, by decide, rfl⟩
  · exact show 2 ≠ 0 by decide
  · exact show 3 ≠ 0 by decide

theorem not_covered : ¬ missing.covers claim.nodes claim.assumptions := by
  intro here
  exact missing_guard (Pair.selection (o := claim) (by decide +kernel)
    here (check_sound _ _ checked)).2

theorem no_certificate (cert : Certificate) :
    check {claim with assumptions := missing.expand} cert = false := by
  cases h : check {claim with assumptions := missing.expand} cert
  · rfl
  · exact False.elim (missing_guard (check_sound _ _ h))

end Example

end Grouped

/-!
### Scratch words at a root-frame meeting point

Both arms have arrived at the same local instruction. Model one aligned,
addressable root scratch frame, with every initialized word interpreted
under a common valuation. A conditional word denotes its selected arm.
The Rust control-flow, address and frame checks, the implementation of
word selection and all other memory are outside this model.
-/
namespace Scratch

abbrev Word (σ : Type) := σ → UInt64

inductive Slot (σ : Type) where
  | absent
  | maybeUnset
  | written (word : Word σ)

abbrev Frame (σ : Type) := Int → Slot σ

variable {σ : Type}

/-- A missing entry on one side is padded with the marker. Two absent
    entries remain absent. A marker also propagates through later joins. -/
def join (guard : σ → Bool) (a b : Frame σ) : Frame σ := fun i =>
  match a i, b i with
  | .absent, .absent => .absent
  | .written x, .written y => .written fun v => if guard v then x v else y v
  | _, _ => .maybeUnset

def store (f : Frame σ) (i : Int) (w : Word σ) : Frame σ :=
  fun j => if j = i then .written w else f j

inductive Access where
  | localWord
  | argument

inductive Op (σ : Type) where
  | read (kind : Access) (offset : Int)
  | write (offset : Int) (word : Word σ)

structure Trace where
  values : List (Access × UInt64)
  trapped : Bool

/-- An unsupported observation stops verification. A supported execution
    retains all reads up to its end, including those before a trap. -/
def run (v : σ) (f : Frame σ) : List (Op σ) → Option Trace
  | [] => some ⟨[], false⟩
  | .write i w :: rest => run v (store f i w) rest
  | .read kind i :: rest =>
    match f i with
    | .absent => some ⟨[], true⟩
    | .maybeUnset => none
    | .written w => (run v f rest).map fun t =>
        {t with values := (kind, w v) :: t.values}

variable {f a b : Frame σ} {i : Int} {g : σ → Bool} {v : σ}
  {ops : List (Op σ)} {t : Trace}

/-- The marker covers every disagreement about initialization. -/
theorem marked (g : σ → Bool) (a b : Frame σ) (i : Int) :
    join g a b i = .maybeUnset ↔
    a i = .maybeUnset ∨ b i = .maybeUnset ∨ ¬ (a i = .absent ↔ b i = .absent) := by
  unfold join
  cases a i <;> cases b i <;> simp

/-- Only two missing entries can justify a trap. Only two written
    entries can justify a value. Any disagreement is unsupported. -/
theorem read_cases (v : σ) (g : σ → Bool) (a b : Frame σ) (i : Int) (kind : Access) :
    (run v (join g a b) [.read kind i] = some ⟨[], true⟩ ↔
      a i = .absent ∧ b i = .absent) ∧
    ((∃ seen, run v (join g a b) [.read kind i] = some ⟨seen, false⟩) ↔
      ∃ x y, a i = .written x ∧ b i = .written y) := by
  cases ha : a i <;> cases hb : b i <;> simp [run, join, ha, hb]

theorem overwrite (g : σ → Bool) (a b : Frame σ) (i : Int) (w : Word σ) :
    store (join g a b) i w = join g (store a i w) (store b i w) := by
  funext j
  by_cases h : j = i <;> simp [store, join, h]

theorem read_back (v : σ) (f : Frame σ) (i : Int) (w : Word σ) (kind : Access) :
    run v f [.write i w, .read kind i] = some ⟨[(kind, w v)], false⟩ := by
  simp [run, store]

/-- If the earlier operations complete without overwriting this offset,
    reading it is unsupported regardless of the rest of the program. -/
theorem blocked {before : List (Op σ)} {seen : List (Access × UInt64)}
    (marker : f i = .maybeUnset) (untouched : ∀ w, Op.write i w ∉ before)
    (reached : run v f before = some ⟨seen, false⟩) (kind : Access) :
    run v f (before ++ .read kind i :: ops) = none := by
  induction before generalizing f seen with
  | nil => simp [run, marker]
  | cons op before ih =>
    have tail : ∀ w, Op.write i w ∉ before :=
      fun w h => untouched w (List.mem_cons_of_mem _ h)
    cases op with
    | write j w =>
      have ne : i ≠ j := by rintro rfl; exact untouched w List.mem_cons_self
      exact ih (f := store f j w) (by simp [store, ne, marker]) tail reached
    | read port j =>
      cases atJ : f j <;> simp only [List.cons_append, run, atJ] at reached ⊢
      · cases reached
      obtain ⟨⟨xs, stop⟩, ok, same⟩ := Option.map_eq_some_iff.mp reached
      cases same
      rw [ih marker tail ok]
      rfl

/-- Every supported trace, including a trap, equals the execution on the
    selected branch. One valuation makes all sequential choices together. -/
theorem exact_trace (ok : run v (join g a b) ops = some t) :
    run v (if g v then a else b) ops = some t := by
  induction ops generalizing a b t with
  | nil => exact ok
  | cons op ops ih =>
    cases op with
    | write i w =>
      rw [run, overwrite] at ok
      rw [run]
      have step := ih ok
      cases guard : g v <;> simpa [guard] using step
    | read port i =>
      cases ha : a i <;> cases hb : b i <;> cases guard : g v <;>
        simp [run, join, ha, hb, guard] at ok ⊢ <;> try exact ok
      all_goals
        obtain ⟨prior, success, rfl⟩ := ok
        have step := ih (a := a) (b := b) success
        simp [guard] at step
        exact ⟨prior, step, rfl⟩

/-- Copying 42 from a single initialized arm into both arms would turn
    a trap on the other arm into a successful argument read. -/
theorem one_sided :
    let a : Frame Bool := fun _ => .written fun _ => 42
    let b : Frame Bool := fun _ => .absent
    let merged := join id a b
    let read : Op Bool := .read .argument (-8)
    run false b [read] = some ⟨[], true⟩ ∧
    run false a [read] = some ⟨[(.argument, 42)], false⟩ ∧
    run false merged [read] = none ∧ run true merged [read] = none ∧
    run false merged [.write (-8) (fun _ => 7), .read .localWord (-8), read] =
      some ⟨[(.localWord, 7), (.argument, 7)], false⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Scratch

/-!
The map part of a joined `remove`. The tag load is reached on both
paths before testing the option. Record the concrete Kotodama nodes for
the membership test, each zero store, each joined map and the cursor.
The next position is opaque. Its interpretation is shared by both sides.
-/
namespace RemoveJoin

abbrev Key := List Rat

structure State (n : Nat) where
  present : FMap
  payload : Fin n → FMap
  position : Rat

variable {n : Nat} {T : Tree Node} {M : Model} {d : Nat → Sem} {ρ : Env}

def State.erase (s : State n) (k : Key) (next : Rat) : State n where
  present := s.present.store k 0
  payload i := (s.payload i).store k 0
  position := next

def State.remove (s : State n) (k : Key) (next : Rat) : State n :=
  if s.present.get k = 1 then s.erase k next else s

def State.read (s : State n) (j : Key) : Option (Fin n → Rat) :=
  if s.present.get j = 1 then some (fun i => (s.payload i).get j) else none

/-- The same key and membership node control every column. -/
structure Column (T : Tree Node) (g : Nat) (key : List Poly) where
  old : Nat
  cleared : Nat
  joined : Nat
  clear : T.get cleared = .store old key ⟨.const 0, 0⟩
  merge : T.get joined = .mapIte g cleared old

structure Layout (T : Tree Node) (n : Nat) where
  key : List Poly
  guard : Nat
  present : Column T guard key
  payload : Fin n → Column T guard key
  code : Nat
  lookup : T.get code = .select present.old key
  test : T.get guard = .eq (.cons 1 [code] (.const (-1)))
  prior : Poly
  advanced : Poly
  position : Nat
  cursor : T.get position = .ite guard advanced prior

variable (l : Layout T n) (d : Nat → Sem) (ρ : Env)

def values (i : Nat) := (d i).num ρ
def key := evalPolys (values d ρ) l.key
def next := l.advanced.eval (values d ρ)

def before : State n where
  present := (d l.present.old).map ρ
  payload i := (d (l.payload i).old).map ρ
  position := l.prior.eval (values d ρ)

def after : State n where
  present := (d l.present.joined).map ρ
  payload i := (d (l.payload i).joined).map ρ
  position := (d l.position).num ρ

theorem membership (fit : Fits M T d) :
    (d l.guard).prop ρ ↔ (before l d ρ).present.get (key l d ρ) = 1 := by
  have tag : (d l.code).num ρ = (before l d ρ).present.get (key l d ρ) := by
    rw [fit l.code, l.lookup]
    rfl
  rw [fit l.guard, l.test]
  simp [Node.sem, IPoly.eval, evalMono, tag]
  <;> grind

theorem column (fit : Fits M T d) (c : Column T l.guard l.key) :
    (d c.joined).map ρ =
      if (before l d ρ).present.get (key l d ρ) = 1
      then ((d c.old).map ρ).store (key l d ρ) 0 else (d c.old).map ρ := by
  have clear : (d c.cleared).map ρ = ((d c.old).map ρ).store (key l d ρ) 0 := by
    rw [fit c.cleared, c.clear]
    simp [Node.sem, Poly.eval, IPoly.eval, key]
    congr 1
    decide +kernel
  rw [fit c.joined, c.merge]
  simp only [Node.sem, membership l d ρ fit, clear]

/-- The joint update is exact as a whole state, including the position
    token even when the underlying payload was already zero. -/
theorem state (fit : Fits M T d) :
    after l d ρ = (before l d ρ).remove (key l d ρ) (next l d ρ) := by
  have cursor : (d l.position).num ρ =
      if (before l d ρ).present.get (key l d ρ) = 1
      then next l d ρ else (before l d ρ).position := by
    rw [fit l.position, l.cursor]
    simp only [Node.sem, membership l d ρ fit]
    rfl
  unfold after State.remove
  rw [column l d ρ fit l.present, cursor]
  simp only [column l d ρ fit]
  split <;> rfl

theorem subsequent_read (fit : Fits M T d) (j : Key) :
    (after l d ρ).read j =
      if key l d ρ = j then none else (before l d ρ).read j := by
  rw [state l d ρ fit]
  unfold State.remove
  by_cases same : key l d ρ = j
  · subst j
    split <;> simp_all [State.read, State.erase, FMap.get_store_same]
  · split <;> simp [State.read, State.erase, FMap.get_store_other _ _ same]

/-- Re-splitting on the original test preserves the result of any
    continuation, including a refusal, a trap or further map operations.
    The payload returned by the successful arm comes from the old map. -/
theorem resume (fit : Fits M T d) {α : Type}
    (hit : (Fin n → Rat) → State n → α) (miss : State n → α) :
    (match (before l d ρ).read (key l d ρ) with
      | some old => hit old (after l d ρ)
      | none => miss (after l d ρ)) =
    (if (before l d ρ).present.get (key l d ρ) = 1 then
       hit (fun i => ((before l d ρ).payload i).get (key l d ρ))
           ((before l d ρ).erase (key l d ρ) (next l d ρ))
     else miss (before l d ρ)) := by
  rw [state l d ρ fit]
  by_cases h : (before l d ρ).present.get (key l d ρ) = 1 <;>
    simp [State.read, State.remove, h]

/-- Writing zero unconditionally can pass every read and still change
    the position seen by the next scan. -/
theorem absent_control :
    let s : State 1 := ⟨.empty, fun _ => .empty, 0⟩
    (∀ j, (s.erase [] 1).read j = (s.remove [] 1).read j) ∧
      (s.erase [] 1).position ≠ (s.remove [] 1).position := by
  dsimp
  constructor
  · intro j
    by_cases h : ([] : Key) = j
    · subst j
      simp [State.read, State.remove, State.erase, FMap.get_store_same, FMap.get_empty]
    · simp [State.read, State.remove, State.erase, FMap.get_store_other _ _ h, FMap.get_empty]
  · decide +kernel

end RemoveJoin

/-!
### Joins of durable maps and the queued ledger

One guard controls all of these fields, but it need not appear in the
same polarity in every node. Numeric conditionals can swap their arms
under a negation. The dispatch permission is a separate Rust flag.
-/
namespace LedgerJoin

open Classical

variable {T : Tree Node} {M : Model} {d : Nat → Sem} {g neg : Nat}
variable {α β : Type} {op : Nat → α → α → Node} {pack : Nat → α}

/-- Sufficient table shapes for a conditional, including folded cases. -/
inductive Select (T : Tree Node) (op : Nat → α → α → Node) (pack : Nat → α) :
    Nat → α → α → α → Prop where
  | node {g a b i} : T.get i = op g a b → Select T op pack g a b (pack i)
  | same {g a} : Select T op pack g a a a
  | yes {g a b} : T.get g = .tt → Select T op pack g a b a
  | no {g a b} : T.get g = .ff → Select T op pack g a b b
  | flip {g h a b z} : T.get g = .not h → Select T op pack h b a z → Select T op pack g a b z

theorem select (ρ : Env) (fit : Fits M T d) (eval : α → β)
    (node : ∀ i g a b, T.get i = op g a b →
      eval (pack i) = if (d g).prop ρ then eval a else eval b)
    {a b z : α} (s : Select T op pack g a b z) :
    eval z = if (d g).prop ρ then eval a else eval b := by
  induction s with
  | node h => exact node _ _ _ _ h
  | same => simp
  | @yes g a b h => simp [fit g, h, Node.sem]
  | @no g a b h => simp [fit g, h, Node.sem]
  | @flip g h a b z e _ ih =>
    rw [ih]
    have negation : (d g).prop ρ ↔ ¬ (d h).prop ρ := by
      rw [fit g, e]
      rfl
    simp [negation]

def atom (i : Nat) : Poly := ⟨.cons 1 [i] (.const 0), 0⟩

theorem scalar (ρ : Env) (fit : Fits M T d) {a b z : Poly}
    (s : Select T Node.ite atom g a b z) :
    z.eval (RemoveJoin.values d ρ) =
      if (d g).prop ρ then a.eval (RemoveJoin.values d ρ) else b.eval (RemoveJoin.values d ρ) := by
  apply select ρ fit (Poly.eval (RemoveJoin.values d ρ)) _ s
  intro i g a b h
  have single : (atom i).eval (RemoveJoin.values d ρ) = (d i).num ρ := by
    simp [atom, Poly.eval, IPoly.eval, evalMono, RemoveJoin.values]
    grind
  rw [single, fit i, h]
  rfl

theorem column (ρ : Env) (fit : Fits M T d) {a b z : Nat}
    (s : Select T Node.mapIte id g a b z) :
    (d z).map ρ = if (d g).prop ρ then (d a).map ρ else (d b).map ρ := by
  apply select ρ fit (fun i => (d i).map ρ) _ s
  intro i g a b h
  simp only [id, fit i, h, Node.sem]

/-- Index each common durable map by its declared number of leaves.
    Both arms must use this same indexing, meaning and width. -/
structure Terms {ι : Type} (width : ι → Nat) where
  balance : Nat
  supply : Nat
  nftOwner : Nat
  queued : Poly
  present : ι → Nat
  leaves : (i : ι) → Fin (width i) → Nat
  positions : ι → Poly

structure State {ι : Type} (width : ι → Nat) where
  balance : FMap
  supply : FMap
  nftOwner : FMap
  queued : Rat
  maps : (i : ι) → RemoveJoin.State (width i)

variable {ι : Type} {width : ι → Nat}

def denote (d : Nat → Sem) (ρ : Env) (t : Terms width) : State width where
  balance := (d t.balance).map ρ
  supply := (d t.supply).map ρ
  nftOwner := (d t.nftOwner).map ρ
  queued := t.queued.eval (RemoveJoin.values d ρ)
  maps i := {
    present := (d (t.present i)).map ρ
    payload := fun j => (d (t.leaves i j)).map ρ
    position := (t.positions i).eval (RemoveJoin.values d ρ) }

structure Layout (T : Tree Node) (g : Nat) (a b z : Terms width) : Prop where
  balance : Select T Node.mapIte id g a.balance b.balance z.balance
  supply : Select T Node.mapIte id g a.supply b.supply z.supply
  nftOwner : Select T Node.mapIte id g a.nftOwner b.nftOwner z.nftOwner
  queued : Select T Node.ite atom g a.queued b.queued z.queued
  present : ∀ i, Select T Node.mapIte id g (a.present i) (b.present i) (z.present i)
  leaves : ∀ i j, Select T Node.mapIte id g (a.leaves i j) (b.leaves i j) (z.leaves i j)
  positions : ∀ i, Select T Node.ite atom g (a.positions i) (b.positions i) (z.positions i)

/-- A join chooses one whole valuation, including queue and scan positions. -/
theorem state (ρ : Env) (fit : Fits M T d) {a b z : Terms width} (l : Layout T g a b z) :
    denote d ρ z = if (d g).prop ρ then denote d ρ a else denote d ρ b := by
  by_cases h : (d g).prop ρ <;>
    simp only [denote, column ρ fit l.balance, column ρ fit l.supply, column ρ fit l.nftOwner,
      scalar ρ fit l.queued, fun i => column ρ fit (l.present i),
      fun i j => column ρ fit (l.leaves i j), fun i => scalar ρ fit (l.positions i),
      h, if_true, if_false]

/-! The fact lists use actual formula IDs. A material implication is an
OR of the complement and the consequent. The arena can flatten an OR
input, discard falsity, deduplicate, stop at truth and fold short lists. -/

def AnyFact (d : Nat → Sem) (ρ : Env) (xs : List Nat) : Prop :=
  ∃ f ∈ xs, (d f).prop ρ

def Holds (d : Nat → Sem) (ρ : Env) (xs : List Nat) : Prop :=
  ∀ f ∈ xs, (d f).prop ρ

def Expands (T : Tree Node) (f : Nat) (xs : List Nat) : Prop :=
  T.get f = .or xs ∨ xs = [f]

def Junction (T : Tree Node) (xs : List Nat) (z : Nat) : Prop :=
  (T.get z = .tt ∧ ∃ i ∈ xs, T.get i = .tt) ∨
  ∃ ys, (∀ i ∈ ys, i ∈ xs) ∧ (∀ i ∈ xs, i ∈ ys ∨ T.get i = .ff) ∧
    (Expands T z ys ∨ (ys = [] ∧ T.get z = .ff))

def Implies (T : Tree Node) (g f z : Nat) : Prop :=
  ∃ n xs ys, Grouped.Opposite T g n ∧ Expands T n xs ∧ Expands T f ys ∧
    Junction T (xs ++ ys) z

theorem opposite (ρ : Env) (fit : Fits M T d) (h : Grouped.Opposite T g neg) :
    (d neg).prop ρ ↔ ¬ (d g).prop ρ := by
  rcases h with h | h | ⟨h, e⟩ | ⟨h, e⟩
  · rw [fit g, h]
    simp [Node.sem]
  · rw [fit neg, h]
    rfl
  · rw [fit g, fit neg, h, e]
    simp [Node.sem]
  · rw [fit g, fit neg, h, e]
    simp [Node.sem]

theorem expands (ρ : Env) (fit : Fits M T d) {f xs} (h : Expands T f xs) :
    (d f).prop ρ ↔ AnyFact d ρ xs := by
  rcases h with h | rfl
  · rw [fit f, h]
    rfl
  · simp [AnyFact]

theorem junction (ρ : Env) (fit : Fits M T d) {xs z} (h : Junction T xs z) :
    (d z).prop ρ ↔ AnyFact d ρ xs := by
  rcases h with ⟨top, i, mem, lit⟩ | ⟨ys, sub, cover, out⟩
  · exact iff_of_true (by rw [fit z, top]; exact True.intro)
      ⟨i, mem, by rw [fit i, lit]; exact True.intro⟩
  · have resolved : (d z).prop ρ ↔ AnyFact d ρ ys := by
      rcases out with e | ⟨rfl, bot⟩
      · exact expands ρ fit e
      · rw [fit z, bot]
        simp [Node.sem, AnyFact]
    rw [resolved]
    constructor
    · rintro ⟨i, hi, p⟩
      exact ⟨i, sub i hi, p⟩
    · rintro ⟨i, hi, p⟩
      rcases cover i hi with hit | bot
      · exact ⟨i, hit, p⟩
      · rw [fit i, bot] at p
        exact False.elim p

theorem implication (ρ : Env) (fit : Fits M T d) {f z} (h : Implies T g f z) :
    (d z).prop ρ ↔ ((d g).prop ρ → (d f).prop ρ) := by
  obtain ⟨n, xs, ys, inv, left, right, disj⟩ := h
  have either : AnyFact d ρ (xs ++ ys) ↔ AnyFact d ρ xs ∨ AnyFact d ρ ys := by
    simp only [AnyFact, List.mem_append, or_and_right, exists_or]
  rw [junction ρ fit disj, either, ← expands ρ fit left, ← expands ρ fit right,
    opposite ρ fit inv]
  by_cases h : (d g).prop ρ <;> simp [h]

/-- Iterate over a suffix in order, skipping occurrences of the exact
    guarding formula and replacing every other fact by an implication. -/
inductive Guarded (T : Tree Node) (g : Nat) : List Nat → List Nat → Prop where
  | nil : Guarded T g [] []
  | skip {xs ys} : Guarded T g xs ys → Guarded T g (g :: xs) ys
  | keep {f i xs ys} : f ≠ g → Implies T g f i → Guarded T g xs ys →
      Guarded T g (f :: xs) (i :: ys)

theorem cons (d : Nat → Sem) (ρ : Env) (f : Nat) (xs : List Nat) :
    Holds d ρ (f :: xs) ↔ (d f).prop ρ ∧ Holds d ρ xs := by
  simp [Holds]

theorem suffix (ρ : Env) (fit : Fits M T d) {xs ys} (s : Guarded T g xs ys) :
    Holds d ρ ys ↔ ((d g).prop ρ → Holds d ρ xs) := by
  induction s with
  | nil => simp [Holds]
  | skip _ ih =>
    rw [cons, ih]
    by_cases h : (d g).prop ρ <;> simp [h]
  | keep _ imp _ ih =>
    rw [cons, cons, implication ρ fit imp, ih]
    by_cases h : (d g).prop ρ <;> simp [h]

/-- The mark is the length of an identical prefix on the two arms. -/
def Joined (T : Tree Node) (g neg mark : Nat) (a b z : List Nat) : Prop :=
  ∃ p xs ys u v, p.length = mark ∧ a = p ++ xs ∧ b = p ++ ys ∧ z = p ++ u ++ v ∧
    Guarded T g xs u ∧ Guarded T neg ys v

theorem append (d : Nat → Sem) (ρ : Env) (a b : List Nat) :
    Holds d ρ (a ++ b) ↔ Holds d ρ a ∧ Holds d ρ b := by
  simp [Holds, or_imp, forall_and]

theorem facts (ρ : Env) (fit : Fits M T d) (inv : Grouped.Opposite T g neg)
    {mark a b z} (s : Joined T g neg mark a b z) :
    Holds d ρ z ↔ if (d g).prop ρ then Holds d ρ a else Holds d ρ b := by
  obtain ⟨p, xs, ys, u, v, _, rfl, rfl, rfl, left, right⟩ := s
  simp only [append, suffix ρ fit left, suffix ρ fit right, opposite ρ fit inv]
  by_cases h : (d g).prop ρ <;> simp [h]

structure Frame {ι : Type} (width : ι → Nat) where
  terms : Terms width
  path : List Nat
  commit : List Nat

/-- Path and commit have independent marks and suffixes. -/
structure Merge (T : Tree Node) (g neg pathMark commitMark : Nat) (a b z : Frame width) : Prop where
  inv : Grouped.Opposite T g neg
  layout : Layout T g a.terms b.terms z.terms
  path : Joined T g neg pathMark a.path b.path z.path
  commit : Joined T g neg commitMark a.commit b.commit z.commit

variable {pathMark commitMark : Nat} {a b z : Frame width}

def observe (d : Nat → Sem) (ρ : Env) (k : State width → α) (s : Frame width) :=
  (Holds d ρ s.path, Holds d ρ s.commit, k (denote d ρ s.terms))

/-- Every function of the projected values sees the same branch as both
    predicates. No truth assumption on either predicate is needed. -/
theorem resume (ρ : Env) (fit : Fits M T d) (s : Merge T g neg pathMark commitMark a b z)
    (k : State width → α) :
    observe d ρ k z = if (d g).prop ρ then observe d ρ k a else observe d ρ k b := by
  unfold observe
  rw [propext (facts ρ fit s.inv s.path), propext (facts ρ fit s.inv s.commit),
    state ρ fit s.layout]
  by_cases h : (d g).prop ρ <;> simp only [h, if_true, if_false]

/-- Use false for execution checks, true for conditions on a committed result. -/
def Reaches (d : Nat → Sem) (ρ : Env) (requireCommit : Bool)
    (k : State width → Prop) (s : Frame width) : Prop :=
  Holds d ρ s.path ∧ (requireCommit = true → Holds d ρ s.commit) ∧ k (denote d ρ s.terms)

/-- With the branch tests in their respective paths, a joined observation
    is possible exactly on the union of the two original arms. -/
theorem branches (ρ : Env) (fit : Fits M T d) (s : Merge T g neg pathMark commitMark a b z)
    (yes : g ∈ a.path) (no : neg ∈ b.path) (requireCommit : Bool) (k : State width → Prop) :
    Reaches d ρ requireCommit k z ↔
      Reaches d ρ requireCommit k a ∨ Reaches d ρ requireCommit k b := by
  unfold Reaches
  rw [facts ρ fit s.inv s.path, propext (facts ρ fit s.inv s.commit), state ρ fit s.layout]
  by_cases h : (d g).prop ρ
  · have miss : ¬ Holds d ρ b.path := fun p => (opposite ρ fit s.inv).mp (p neg no) h
    simp [h, miss]
  · have miss : ¬ Holds d ρ a.path := fun p => h (p g yes)
    simp [h, miss]

/-- The dispatcher can proceed after a successful conjunction on either
    polarity. A single enabled arm does not suffice for this rule. -/
theorem dispatch (cond : Prop) (a b : Bool) (enabled : (a && b) = true) :
    (if cond then a else b) = true := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp enabled
  simp [ha, hb]

theorem dispatch_control : (true && false) ≠ (if True then true else false) := by
  decide +kernel

namespace Example

def zero : Poly := ⟨.const 0, 0⟩
def one : Poly := ⟨.const 1, 0⟩

/-- The merge guard is #1, the negation of #0. The map keeps #1 and the
    numeric term tests #0 with reversed arms. The final OR guards #8. -/
def table : Tree Node :=
  .node 4
    (.node 2 (.node 1 (.leaf (.bool 0)) (.leaf (.not 0))) (.node 3 (.leaf .tt) (.leaf .ff)))
    (.node 6 (.node 5 (.leaf .mapEmpty) (.leaf (.store 4 [zero] one)))
      (.node 8 (.node 7 (.leaf (.mapIte 1 5 4)) (.leaf (.ite 0 zero one)))
        (.node 9 (.leaf (.bool 1)) (.leaf (.or [0, 8])))))

def singleWidth (_ : Unit) := 1

def terms (m : Nat) (n : Poly) : Terms singleWidth :=
  ⟨m, m, 4, n, fun _ => m, fun _ _ => m, fun _ => n⟩

def left : Frame singleWidth := ⟨terms 5 one, [2, 1], [2, 8]⟩
def right : Frame singleWidth := ⟨terms 4 zero, [2, 0], [2, 3]⟩
def joined : Frame singleWidth := ⟨terms 6 (atom 7), [2], [2, 9, 1]⟩

/-- Both paths skip the repeated guard. The second commit implication
    reduces to a single ID after discarding false. -/
theorem shape : Merge table 1 0 1 1 left right joined := by
  have m : Select table Node.mapIte id 1 5 4 6 := .node (i := 6) rfl
  have n : Select table Node.ite atom 1 one zero (atom 7) :=
    .flip (h := 0) rfl (.node (i := 7) rfl)
  have yes : Implies table 1 8 9 :=
    ⟨0, [0], [8], .inl rfl, .inr rfl, .inr rfl, .inr
      ⟨[0, 8], fun _ h => h, fun _ h => .inl h, .inl (.inl rfl)⟩⟩
  have no : Implies table 0 3 1 := by
    refine ⟨1, [1], [3], .inr (.inl rfl), .inr rfl, .inr rfl, .inr
      ⟨[1], by simp, ?_, .inl (.inr rfl)⟩⟩
    intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact .inl (by decide)
    · exact .inr rfl
  exact ⟨.inl rfl, ⟨m, m, .same, n, fun _ => m, fun _ _ => m, fun _ => n⟩,
    ⟨[2], [1], [0], [], [], rfl, rfl, rfl, rfl, .skip .nil, .skip .nil⟩,
    ⟨[2], [8], [3], [9], [1], rfl, rfl, rfl, rfl,
      .keep (by decide) yes .nil, .keep (by decide) no .nil⟩⟩

/-- The left arm can commit even though the right arm cannot. The right
    arm can still execute. Its queue differs from the left queue. -/
theorem outcome (M : Model) :
    let val := sem M table.get
    Holds val .zero joined.path ∧
    (Holds val .zero joined.commit ↔ ¬ M.bool 0 ∧ M.bool 1) ∧
    (denote val .zero joined.terms).queued = if M.bool 0 then 0 else 1 := by
  let val := sem M table.get
  have fit : Fits M table val := fits_sem M (by decide +kernel)
  have test : (val 1).prop .zero ↔ ¬ M.bool 0 := Iff.rfl
  have tc : (val 2).prop .zero := True.intro
  have fc : ¬ (val 3).prop .zero := id
  have e : (val 8).prop .zero ↔ M.bool 1 := Iff.rfl
  have q1 : (denote val .zero left.terms).queued = 1 := by
    change one.eval (RemoveJoin.values val .zero) = 1
    simp only [one, Poly.eval, IPoly.eval]
    decide +kernel
  have q0 : (denote val .zero right.terms).queued = 0 := by
    change zero.eval (RemoveJoin.values val .zero) = 0
    simp only [zero, Poly.eval, IPoly.eval]
    decide +kernel
  change Holds val .zero [2] ∧ (Holds val .zero joined.commit ↔ _) ∧
    (denote val .zero joined.terms).queued = _
  refine ⟨by simp [Holds, tc], ?_, ?_⟩
  · rw [facts .zero fit shape.inv shape.commit]
    change (if (val 1).prop .zero then Holds val .zero [2, 8] else Holds val .zero [2, 3]) ↔ _
    by_cases p : M.bool 0 <;> simp [test, p, tc, fc, e, Holds]
  · rw [state .zero fit shape.layout]
    by_cases p : M.bool 0 <;> simp [test, p, q1, q0]

/-- Requiring both commits would exclude the selected left arm. -/
theorem inactive_control :
    let val := sem { Kotodama.Examples.model with bool := fun i => i = 1 } table.get
    Holds val .zero joined.commit ∧ ¬ Holds val .zero right.commit := by
  have h := outcome { Kotodama.Examples.model with bool := fun i => i = 1 }
  exact ⟨h.2.1.mpr ⟨by decide, rfl⟩, fun bad => bad 3 (by decide)⟩

/-- A failed commit does not justify ruling out an execution check. -/
theorem path_control :
    let val := sem { Kotodama.Examples.model with bool := fun i => i = 0 } table.get
    Holds val .zero joined.path ∧ ¬ Holds val .zero joined.commit := by
  have h := outcome { Kotodama.Examples.model with bool := fun i => i = 0 }
  exact ⟨h.1, fun bad => (h.2.1.mp bad).1 rfl⟩

/-- Reading the wrong queue can change an observation even if every
    ledger and durable map is left unchanged. -/
theorem queue_control :
    let val := sem { Kotodama.Examples.model with bool := fun i => i = 1 } table.get
    let observed := denote val .zero joined.terms
    let mixed := { observed with queued := (denote val .zero right.terms).queued }
    observed.balance = mixed.balance ∧ observed.supply = mixed.supply ∧
    observed.nftOwner = mixed.nftOwner ∧ observed.maps = mixed.maps ∧
    observed.queued ≠ mixed.queued := by
  let witness : Model := { Kotodama.Examples.model with bool := fun i => i = 1 }
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change (denote (sem witness table.get) .zero joined.terms).queued ≠
    zero.eval (RemoveJoin.values (sem witness table.get) .zero)
  rw [(outcome witness).2.2, if_neg (show ¬ witness.bool 0 by decide)]
  simp only [zero, Poly.eval, IPoly.eval]
  decide +kernel

end Example

end LedgerJoin

/-! The native lifecycle guard is a chain of short-circuit tests.
    A comparison can use an individual consequent when the *whole*
    flattened guard is present in the same positive conjunction. -/
namespace ShortCircuit

variable {M : Model} {T : Tree Node} {d : Nat → Sem} {ρ : Env}
  {outer clause neg guard value other part : Nat} {start rest : List Nat}

/-- This includes the two-part case and the flattened suffix after
    several oracle checks. Earlier, unrelated conjuncts can be present. -/
theorem suffix (fit : Fits M T d)
    (shape : T.get outer = .and (start ++ clause :: rest))
    (imp : T.get clause = .or [neg, value]) (inv : T.get neg = .not guard)
    (all : rest = [guard] ∨ T.get guard = .and rest)
    (holds : (d outer).prop ρ) : (d value).prop ρ := by
  rw [fit outer, shape] at holds
  have rule := holds clause (by simp)
  have good : (d guard).prop ρ := by
    rcases all with rfl | group
    · exact holds guard (by simp)
    rw [fit guard, group]
    exact fun i h => holds i (by simp [h])
  rw [fit clause, imp] at rule
  obtain ⟨i, seen, yes⟩ := rule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl
  · rw [fit i, inv] at yes
    exact absurd good yes
  · exact yes

/-- The two retained facts may come from different paths being compared.
    Their conjunction excludes either an entire alternative or any one
    of its disjuncts. No extra path facts are used. -/
theorem exclude (fit : Fits M T d)
    (inv : T.get neg = .not guard)
    (pair : T.get guard = .and [value, other] ∨ T.get guard = .and [other, value])
    (member : part = value ∨ ∃ xs, T.get value = .or xs ∧ part ∈ xs)
    (denied : (d neg).prop ρ) (present : (d other).prop ρ) : ¬(d part).prop ρ := by
  intro hit
  have yes : (d value).prop ρ := by
    rcases member with rfl | ⟨xs, group, mem⟩
    · exact hit
    rw [fit value, group]
    exact ⟨part, mem, hit⟩
  rw [fit neg, inv] at denied
  apply denied
  rcases pair with h | h <;> rw [fit guard, h] <;>
    intro i hi <;> simp at hi <;> rcases hi with rfl | rfl <;> assumption

/-- Missing the second guard admits the false conclusion even when
    the implication and the first guard both hold. -/
theorem partial_control : ∃ a b c : Prop, a ∧ (¬(a ∧ b) ∨ c) ∧ ¬c :=
  ⟨True, False, False, trivial, Or.inl (fun h => h.2), id⟩

end ShortCircuit

/-! Successful checks have no failure premise. A positive implication
must follow from this pair's path facts alone. A proved contradiction
can discharge every observable component for this one pair of returns. -/
namespace Success

open LedgerJoin

variable {o : Obligation} {T : Tree Node} {xs ys : List Nat}
  {M : Model} {d : Nat → Sem} {ρ : Env}

def localOnly (xs ys used : List Nat) : Prop :=
  ∀ i ∈ used, i ∈ xs ∨ i ∈ ys

def merged (xs ys : List Nat) : List Nat := (xs ++ ys).eraseDups

theorem replay (here : localOnly xs ys o.assumptions) (sub : InstanceOf m small o)
    (cert : Certificate) (accepted : check small cert = true) :
    Valid {o with assumptions := merged xs ys} := by
  intro model env facts
  exact Comparison.replay sub cert accepted model env fun i mem =>
    facts i (by simpa [merged, List.mem_eraseDups] using here i mem)

/-- A literal may follow from several guarded facts. Record only original
    clauses and leaves in the support. Every other alternative in the
    selected clause must have a proved complement. -/
inductive Supported (T : Tree Node) (input : List Nat) : Nat → Prop where
  | direct {i} (mem : i ∈ input) : Supported T input i
  | conjunct {i goal parts} (prior : Supported T input i)
      (shape : T.get i = .and parts) (part : goal ∈ parts) : Supported T input goal
  | excluded {i group parts k goal} (prior : Supported T input i)
      (denial : T.get i = .not group) (shape : T.get group = .or parts)
      (part : k ∈ parts) (opposed : Grouped.Opposite T k goal) : Supported T input goal
  | resolve {i goal : Nat} {parts needed : List Nat} (mem : i ∈ input) (shape : T.get i = .or parts)
      (prior : ∀ j ∈ needed, Supported T input j)
      (rest : ∀ k ∈ parts, k = goal ∨ ∃ j ∈ needed, Grouped.Opposite T k j) :
      Supported T input goal

theorem support {input : List Nat} {goal : Nat} (fit : Fits M T d)
    (h : Supported T input goal) (facts : Holds d ρ input) : (d goal).prop ρ := by
  induction h with
  | direct mem => exact facts _ mem
  | @conjunct i _ _ _ shape part ih =>
    rw [fit i,shape] at ih
    exact ih _ part
  | @excluded i group _ k _ _ denial shape part opposed ih =>
    rw [fit i,denial] at ih
    change ¬ (d group).prop ρ at ih
    rw [fit group,shape] at ih
    exact (opposite ρ fit opposed).mpr (fun yes => ih ⟨k,part,yes⟩)
  | @resolve i parts needed g mem shape prior rest ih =>
    have clause := facts _ mem
    rw [fit i, shape] at clause
    obtain ⟨k,hit,yes⟩ := clause
    rcases rest k hit with rfl | ⟨j,found,inv⟩
    · exact yes
    · exact False.elim ((opposite ρ fit inv).mp (ih j found) yes)

theorem propagation (ordered : o.nodes.ordered 0 = true)
    (here : localOnly xs ys o.assumptions)
    (h : Supported o.nodes o.assumptions o.goal) :
    Valid {o with assumptions := merged xs ys} := by
  intro model env facts
  exact support (fits_sem model ordered) h (ρ := env) fun i mem =>
    facts i (by simpa [merged, List.mem_eraseDups] using here i mem)

theorem incompatible (ordered : o.nodes.ordered 0 = true)
    (here : localOnly xs ys o.assumptions) (bot : o.nodes.get o.goal = .ff)
    (proved : Valid o) (a : Holds (sem M o.nodes.get) ρ xs)
    (b : Holds (sem M o.nodes.get) ρ ys) : False := by
  have impossible := proved M ρ fun i mem => (here i mem).elim (a i) (b i)
  rw [fits_sem M ordered o.goal, bot] at impossible
  exact impossible

/-- Check the full Cartesian product. One matching pair cannot stand
    in for all possible pairs. An observable can include the ordered
    queue, return data, map lookups and any scalar values. -/
theorem returns {α β : Type} {left right : List α} (path : α → List Nat)
    (values : α → β) (T : Tree Node) (ordered : T.ordered 0 = true)
    (pairs : ∀ x ∈ left, ∀ y ∈ right,
      (∃ o : Obligation, o.nodes = T ∧ localOnly (path x) (path y) o.assumptions ∧
        o.nodes.get o.goal = .ff ∧ Valid o) ∨
      (Holds (sem M T.get) ρ (path x) → Holds (sem M T.get) ρ (path y) → values x = values y))
    {x y : α} (lx : x ∈ left) (ry : y ∈ right)
    (a : Holds (sem M T.get) ρ (path x)) (b : Holds (sem M T.get) ρ (path y)) :
    values x = values y := by
  rcases pairs x lx y ry with ⟨o,rfl,here,bot,valid⟩ | compared
  · exact False.elim (incompatible ordered here bot valid a b)
  · exact compared a b

/-- Removing decisions from a replay key preserves every enabled
    source outcome. Keep the complete VM facts in the comparison. -/
theorem earlier {α : Type} (kept rest : List Nat)
    (source : List α) (path : α → List Nat) (observable : α → Prop)
    (compared : ∀ x ∈ source, Holds d ρ (kept ++ path x) →
      Holds d ρ (kept ++ rest) → observable x)
    {x} (member : x ∈ source) (actual : Holds d ρ ((kept ++ rest) ++ path x)) :
    observable x := by
  rw [append, append] at actual
  exact compared x member ((append ..).mpr ⟨actual.1.1,actual.2⟩)
    ((append ..).mpr actual.1)

theorem missing_control :
    ∃ p q r : Prop, (p ∨ q) ∧ (¬p ∨ r) ∧ ¬r ∧ q :=
  ⟨False,True,False,Or.inr trivial,Or.inl id,id,trivial⟩

end Success

/-! Check a complete joined clause directly against the concrete node
    table, including groups of alternatives excluded by one premise.
    Both polarities keep the negation on its original side. -/
namespace Clause

open LedgerJoin

noncomputable def denies (t : Tree Node) (fact part : Nat) : Bool :=
  (match t.get part with
   | .not i => i == fact
   | _ => false) ||
  (match t.get fact with
   | .not i => i == part || match t.get i with
     | .or group => group.contains part
     | _ => false
   | _ => false)

noncomputable def covered (o : Obligation) : Bool :=
  o.assumptions.any fun major =>
    match o.nodes.get major with
    | .or parts => parts.all fun part =>
      part == o.goal || o.assumptions.any fun fact => denies o.nodes fact part
    | _ => false

variable {t : Tree Node} {M : Model} {d : Nat → Sem} {ρ : Env} {fact part : Nat}

theorem excluded (fit : Fits M t d) (yes : denies t fact part)
    (holds : (d fact).prop ρ) (hit : (d part).prop ρ) : False := by
  unfold denies at yes
  rcases Bool.or_eq_true_iff.mp yes with a | b
  · split at a <;> try contradiction
    rename_i i eq
    have same : i = fact := eq_of_beq a
    rw [fit part, eq, same] at hit
    exact hit holds
  · split at b <;> try contradiction
    rename_i i eq
    rw [fit fact, eq] at holds
    apply holds
    rcases Bool.or_eq_true_iff.mp b with direct | group
    · rw [eq_of_beq direct]
      exact hit
    · split at group <;> try contradiction
      rename_i parts shape
      rw [fit i, shape]
      exact ⟨part, by simpa using group, hit⟩

theorem correct {o : Obligation} (order : o.nodes.ordered 0) (ok : covered o) :
    Valid o := by
  intro m env facts
  have fit := fits_sem m order
  obtain ⟨major, mem, all⟩ := List.any_eq_true.mp ok
  have holds := facts major mem
  split at all <;> try contradiction
  rename_i parts shape
  rw [fit major, shape] at holds
  obtain ⟨i, found, hit⟩ := holds
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all i found) with goal | excludedBy
  · rwa [← eq_of_beq goal]
  obtain ⟨p, prior, denied⟩ := List.any_eq_true.mp excludedBy
  exact False.elim (excluded fit denied (facts p prior) hit)

open Grouped.Example in
theorem controls :
    Valid claim ∧
    Valid {claim with assumptions := [7, 5, 6], goal := 3} ∧
    covered {claim with assumptions := [7, 5, 6]} = false ∧
    covered {claim with assumptions := [7, 5, 6], goal := 2} = false :=
  ⟨correct (by decide +kernel) (by decide +kernel),
   correct (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- A positive premise excludes a negative alternative. Changing its
    polarity reopens that alternative, even when the other node matches. -/
def negative : Obligation :=
  ⟨.node 2 (.node 1 (.leaf (.bool 0)) (.leaf (.not 0)))
    (.node 3 (.leaf (.bool 1)) (.leaf (.or [1, 2]))), 4, [0, 3], 2⟩

theorem polarity :
    Valid negative ∧ covered {negative with assumptions := [1, 3]} = false :=
  ⟨correct (by decide +kernel) (by decide +kernel), by decide +kernel⟩

end Clause

/-!
### Ordered effects in the Kotodama model

Interpret the distinguished queue symbols with an injective integer code
for lists of events. Host decisions and results may depend on the entire
prefix. The interpretation changes no other symbols. A term witness must
use the real table for both the predecessor and every operand of an append.
-/
namespace QueueTrace

open LedgerJoin

/-- The function ID includes the label and arity of a queued effect.
    Payloads retain all leaves in order, including repeated values. -/
structure Event where
  symbol : Nat
  args : List Rat
  deriving DecidableEq

private def pair (x y : Nat) := (x + y) * (x + y) + x

private theorem pair_lt {x y z w : Nat} (h : x + y < z + w) : pair x y < pair z w := by
  have h' := Nat.mul_le_mul h h
  simp only [Nat.succ_mul, Nat.mul_succ] at h'
  unfold pair
  omega

private theorem unpair {x y z w : Nat} (h : pair x y = pair z w) : x = z ∧ y = w := by
  have sum : x + y = z + w := by
    rcases Nat.lt_trichotomy (x + y) (z + w) with below | same | above
    · exact False.elim ((Nat.ne_of_lt (pair_lt below)) h)
    · exact same
    · exact False.elim ((Nat.ne_of_lt (pair_lt above)) h.symm)
  unfold pair at h
  rw [sum] at h
  omega

private def signed : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

private theorem sign {x y : Int} (eq : signed x = signed y) : x = y := by
  cases x <;> cases y <;> simp only [signed] at eq
  · congr 1 <;> omega
  · omega
  · omega
  · congr 1 <;> omega

private def pack {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => (pair (f x) (pack f xs)).succ

private theorem unpack {α : Type} {f : α → Nat} (hf : ∀ x y, f x = f y → x = y)
    {xs ys : List α} (eq : pack f xs = pack f ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := unpair (Nat.succ.inj eq)
      rw [hf x y a,ih b]

/-- An unbounded mathematical code. No assumption on a cryptographic digest. -/
def code (xs : List Event) : Int :=
  Int.ofNat (pack (fun e => pair e.symbol (pack (fun r : Rat => pair (signed r.num) r.den) e.args)) xs)

theorem unique {xs ys : List Event} (eq : code xs = code ys) : xs = ys := by
  refine unpack ?_ (Int.ofNat.inj eq)
  rintro ⟨f,as⟩ ⟨g,bs⟩ h
  obtain ⟨rfl,args⟩ := unpair h
  refine congrArg (Event.mk f) (unpack ?_ args)
  intro x y same
  obtain ⟨num,den⟩ := unpair same
  exact Rat.ext (sign num) den

open Classical in
noncomputable def history (q : Rat) : List Event :=
  if h : ∃ xs, (code xs : Rat) = q then h.choose else []

theorem recover (xs : List Event) : history (code xs) = xs := by
  have h : ∃ ys, (code ys : Rat) = (code xs : Rat) := ⟨xs,rfl⟩
  rw [history,dif_pos h]
  exact unique (Rat.intCast_inj.mp h.choose_spec)

/-- Integer-valued queue constructors and prefix readers must be distinct.
    Predicates have their own symbol space. -/
inductive Role where
  | append
  | result
  | ordinary

structure Symbols where
  opening : Nat
  kind : Nat → Role
  sensitive : Nat → Bool

structure Host where
  initial : List Event
  result : Nat → List Event → List Rat → Int
  accepts : Nat → List Event → List Rat → Prop

/-- Interpret transfer scope, child admission and child results using the
    actual ordered prefix. Other predicates and functions retain the given
    interpretation. Cases with no predecessor have no special meaning. -/
noncomputable def model (M : Model) (s : Symbols) (h : Host) : Model :=
  { M with
    intConst := fun i => if i = s.opening then code h.initial else M.intConst i
    intFun := fun f args =>
      match s.kind f, args with
      | .append, q :: rest => code (history q ++ [⟨f,rest⟩])
      | .result, q :: rest => h.result f (history q) rest
      | _, _ => M.intFun f args
    pred := fun f args =>
      match s.sensitive f, args with
      | true, q :: rest => h.accepts f (history q) rest
      | _, _ => M.pred f args }

/-- Describe the nodes that construct a queue, including guarded joins.
    The payload polynomials can contain arbitrary terms from this table. -/
inductive Trace (s : Symbols) (T : Tree Node) : Poly → Type where
  | start {i} (var : T.get i = .var .int s.opening) : Trace s T (atom i)
  | push {i p} (prev : Trace s T p) (f : Nat) (args : List Poly)
      (role : s.kind f = .append) (app : T.get i = .app .int f (p :: args)) :
      Trace s T (atom i)
  | join {g a b z} (left : Trace s T a) (right : Trace s T b)
      (guarded : Select T Node.ite atom g a b z) : Trace s T z

variable {s : Symbols} {T : Tree Node} {p q : Poly} {M : Model} {h : Host}
  {d : Nat → Sem} {ρ : Env}

open Classical in
noncomputable def events (d : Nat → Sem) (ρ : Env) : {p : Poly} → Trace s T p → List Event
  | _, .start _ => []
  | _, .push prev f args _ _ =>
    events d ρ prev ++ [⟨f,evalPolys (RemoveJoin.values d ρ) args⟩]
  | _, .join (g := g) left right _ =>
    if (d g).prop ρ then events d ρ left else events d ρ right

theorem encoding (fit : Fits (model M s h) T d) (ρ : Env) (t : Trace s T p) :
    p.eval (RemoveJoin.values d ρ) = (code (h.initial ++ events d ρ t) : Rat) := by
  induction t with
  | @start i var =>
    rw [show (atom i).eval (RemoveJoin.values d ρ) = _ from Poly.eval_term _ i]
    simp [RemoveJoin.values,fit i,var,Node.sem,model,events]
  | @push i p prev f args role app ih =>
    rw [show (atom i).eval (RemoveJoin.values d ρ) = _ from Poly.eval_term _ i]
    change (d i).num ρ = _
    rw [fit i,app]
    change ((model M s h).intFun f
      (p.eval (RemoveJoin.values d ρ) :: evalPolys (RemoveJoin.values d ρ) args) : Rat) = _
    rw [ih]
    simp [model,role,recover,events]
  | @join g a b z left right guarded ihA ihB =>
    rw [scalar ρ fit guarded,ihA,ihB,events]
    split <;> rfl

theorem equality (fit : Fits (model M s h) T d) (ρ : Env)
    (a : Trace s T p) (b : Trace s T q) :
    p.eval (RemoveJoin.values d ρ) = q.eval (RemoveJoin.values d ρ) ↔
      events d ρ a = events d ρ b := by
  rw [encoding fit ρ a,encoding fit ρ b,Rat.intCast_inj]
  exact ⟨fun eq => List.append_cancel_left (unique eq),fun eq => by rw [eq]⟩

theorem predicate (fit : Fits (model M s h) T d) (ρ : Env)
    (t : Trace s T p) {i f : Nat} {args : List Poly}
    (sensitive : s.sensitive f = true) (node : T.get i = .pred f (p :: args)) :
    (d i).prop ρ ↔ h.accepts f (h.initial ++ events d ρ t)
      (evalPolys (RemoveJoin.values d ρ) args) := by
  rw [fit i,node]
  change (model M s h).pred f
    (p.eval (RemoveJoin.values d ρ) :: evalPolys (RemoveJoin.values d ρ) args) ↔ _
  rw [encoding fit ρ t]
  simp [model,sensitive,recover]

theorem result (fit : Fits (model M s h) T d) (ρ : Env)
    (t : Trace s T p) {i f : Nat} {args : List Poly}
    (sensitive : s.kind f = .result) (node : T.get i = .app .int f (p :: args)) :
    (d i).num ρ = (h.result f (h.initial ++ events d ρ t)
      (evalPolys (RemoveJoin.values d ρ) args) : Rat) := by
  rw [fit i,node]
  change ((model M s h).intFun f
    (p.eval (RemoveJoin.values d ρ) :: evalPolys (RemoveJoin.values d ρ) args) : Rat) = _
  rw [encoding fit ρ t]
  simp [model,sensitive,recover]

/-- Refusal comparisons use the entire prefix as the first input. Distinct
    request bindings must be compared separately by the caller. -/
theorem inputs (fit : Fits (model M s h) T d) (ρ : Env)
    (a : Trace s T p) (b : Trace s T q) (xs ys : List Poly) :
    evalPolys (RemoveJoin.values d ρ) (p :: xs) = evalPolys (RemoveJoin.values d ρ) (q :: ys) ↔
      events d ρ a = events d ρ b ∧
      evalPolys (RemoveJoin.values d ρ) xs = evalPolys (RemoveJoin.values d ρ) ys := by
  simp only [evalPolys,List.map_cons,List.cons.injEq,equality fit ρ a b]

/-- Use the verifier's own literal matcher, including its normalization and
    constant simplifications. The equation must describe these two queues. -/
theorem literal (fit : Fits (model M s h) T d) (ρ : Env)
    (a : Trace s T p) (b : Trace s T q) {goal : Nat}
    (matchesGoal : eqLit T 0 (p.diff q) (.pos goal) = true) :
    (d goal).prop ρ ↔ events d ρ a = events d ρ b :=
  (eqLit_diff fit (int_zero d) matchesGoal ρ).trans (equality fit ρ a b)

structure Outcome (s : Symbols) (T : Tree Node) where
  path : List Nat
  term : Poly
  trace : Trace s T term

/-- Each pair must be excluded with a contradiction or have a proof of
    queue equality under assumptions present on the two paths. -/
def Compared (a b : Outcome s T) :=
  ∃ o : Obligation, o.nodes = T ∧ Success.localOnly a.path b.path o.assumptions ∧
    (T.get o.goal = .ff ∨ eqLit T 0 (a.term.diff b.term) (.pos o.goal) = true) ∧ Valid o

theorem pairwise (ordered : T.ordered 0 = true) {a b : Outcome s T}
    (ok : Compared a b) (left : Holds (sem (model M s h) T.get) ρ a.path)
    (right : Holds (sem (model M s h) T.get) ρ b.path) :
    events (sem (model M s h) T.get) ρ a.trace = events (sem (model M s h) T.get) ρ b.trace := by
  obtain ⟨o,rfl,localFacts,shape,valid⟩ := ok
  rcases shape with gone | eq
  · exact False.elim (Success.incompatible ordered localFacts gone valid left right)
  · apply (literal (fits_sem _ ordered) ρ a.trace b.trace eq).mp
    exact valid _ _ fun i hit => (localFacts i hit).elim (left i) (right i)

/-- Two enabled outcomes agree at every cut, including a cut after a
    repeated event. A deterministic host may retain arbitrary private state,
    emit multiple operations per event, fail, or roll back. -/
theorem replay (ordered : T.ordered 0 = true) {source bytecode : List (Outcome s T)}
    (pairs : ∀ a ∈ source, ∀ b ∈ bytecode, Compared a b)
    {a b : Outcome s T} (memberA : a ∈ source) (memberB : b ∈ bytecode)
    (left : Holds (sem (model M s h) T.get) ρ a.path)
    (right : Holds (sem (model M s h) T.get) ρ b.path) :
    let xs := events (sem (model M s h) T.get) ρ a.trace
    let ys := events (sem (model M s h) T.get) ρ b.trace
    xs = ys ∧ ∀ (α : Type) (run : List Event → α) (n : Nat),
      run (h.initial ++ xs.take n) = run (h.initial ++ ys.take n) ∧ xs.drop n = ys.drop n := by
  have eq := pairwise ordered (pairs a memberA b memberB) left right
  exact ⟨eq,fun _ _ n => by rw [eq]; exact ⟨rfl,rfl⟩⟩

namespace Example

/-- Synthetic symbols for transfer, a view, and a result of that view.
    The view can see the first transfer. Its result is the amount of the
    optional second transfer. -/
def symbols : Symbols :=
  ⟨0, fun f => if f = 1 then .result else .append, fun f => f == 2⟩

def amount (x : Int) : Poly := ⟨.const x,0⟩

def payment (qty : Poly) := [amount 10,amount 11,amount 12,qty]

def request := [amount 99,amount 12]

noncomputable def table : Tree Node :=
  .node 5
    (.node 2
      (.node 1 (.leaf (.var .int 0)) (.leaf (.app .int 3 (atom 0 :: payment (amount 2)))))
      (.node 3 (.leaf (.pred 2 (atom 1 :: request)))
        (.node 4 (.leaf (.app .int 1 (atom 1 :: request))) (.leaf (.app .int 4 (atom 1 :: request))))))
    (.node 8
      (.node 6 (.leaf (.eq (atom 3).num))
        (.node 7 (.leaf (.app .int 3 (atom 4 :: payment (atom 3))))
          (.leaf (.ite 5 (atom 4) (atom 6)))))
      (.node 9 (.leaf (.eq ((atom 4).diff (atom 7))))
        (.node 10 (.leaf (.eq ((atom 6).diff (atom 7)))) (.leaf (.not 5)))))

noncomputable def claim : Obligation := ⟨table,11,[10],9⟩

def certificate : Certificate :=
  ⟨.leaf .tt, [], .leaf 0, .leaf (.ite 7 (.pos 8) (.pos 9)), 8, .leaf [], .leaf .none, 4,
    .split 5 (.hyp 10) (.split 9 .goal (.lem 0))⟩

theorem checked : check claim certificate = true := by decide +kernel

def first : Trace symbols table (atom 1) :=
  .push (i := 1) (.start (i := 0) rfl) 3 (payment (amount 2)) rfl rfl

def viewCall : Trace symbols table (atom 4) :=
  .push (i := 4) first 4 request rfl rfl

def second : Trace symbols table (atom 6) :=
  .push (i := 6) viewCall 3 (payment (atom 3)) rfl rfl

def optional : Trace symbols table (atom 7) :=
  .join viewCall second (.node (g := 5) (i := 7) rfl)

def source : Outcome symbols table := ⟨[2,10],_,second⟩
def bytecode : Outcome symbols table := ⟨[2],_,optional⟩

theorem compared : Compared source bytecode := by
  refine ⟨claim,rfl,?_,.inr (by decide +kernel),check_sound _ _ checked⟩
  intro i hit
  have : i = 10 := List.mem_singleton.mp hit
  exact .inl (this ▸ by decide +kernel)

def transfer (qty : Int) : Event := ⟨3,[10,11,12,qty]⟩
def child : Event := ⟨4,[99,12]⟩

def quote (h : Host) := h.result 1 (h.initial ++ [transfer 2]) child.args

def admitted (h : Host) := h.accepts 2 (h.initial ++ [transfer 2]) child.args

theorem setup (fit : Fits (model M symbols h) table d) :
    ((d 2).prop .zero ↔ admitted h) ∧ (d 3).num .zero = (quote h : Rat) ∧
    ((d 5).prop .zero ↔ quote h = 0) ∧ ((d 10).prop .zero ↔ quote h ≠ 0) := by
  have prior : events d .zero first = [transfer 2] := by
    simp [first,events,transfer,payment,amount,evalPolys,Poly.eval,IPoly.eval] <;> decide +kernel
  have args : evalPolys (RemoveJoin.values d .zero) request = child.args := by
    simp [request,child,amount,evalPolys,Poly.eval,IPoly.eval] <;> decide +kernel
  have value := result fit .zero first (i := 3) (f := 1) (args := request) rfl rfl
  have allowed := predicate fit .zero first (i := 2) (f := 2) (args := request) rfl rfl
  rw [prior,args] at value allowed
  have zero : (d 5).prop .zero ↔ quote h = 0 := by
    rw [fit 5,show table.get 5 = .eq (IPoly.term 3) from rfl]
    change (IPoly.term 3).eval (RemoveJoin.values d .zero) = 0 ↔ _
    rw [IPoly.eval_term]
    change (d 3).num .zero = 0 ↔ _
    rw [value]
    simp [quote]
  refine ⟨allowed,value,zero,?_⟩
  rw [fit 10,show table.get 10 = .not 5 from rfl]
  exact not_congr zero

theorem paid (M : Model) (h : Host) (yes : admitted h) (nonzero : quote h ≠ 0) :
    let d := sem (model M symbols h) table.get
    events d .zero optional = [transfer 2,child,transfer (quote h)] := by
  have ordered : table.ordered 0 = true := by decide +kernel
  have fit := fits_sem (model M symbols h) ordered
  obtain ⟨guard,value,_,test⟩ := setup fit
  have src : Holds (sem (model M symbols h) table.get) .zero source.path := by
    intro i hi
    change i ∈ [2,10] at hi
    simp at hi
    rcases hi with rfl | rfl
    · exact guard.mpr yes
    · exact test.mpr nonzero
  have vm : Holds (sem (model M symbols h) table.get) .zero bytecode.path := by
    intro i hi
    have : i = 2 := List.mem_singleton.mp hi
    exact this ▸ guard.mpr yes
  have same := pairwise ordered compared src vm
  refine same.symm.trans ?_
  change events _ _ second = _
  have v := Poly.eval_term (RemoveJoin.values (sem (model M symbols h) table.get) .zero) 3
  rw [show RemoveJoin.values (sem (model M symbols h) table.get) .zero 3 = _ from value] at v
  simp only [second,events,viewCall,first,payment,request,evalPolys,List.map_cons,
    List.map_nil,show atom 3 = Poly.term 3 from rfl,v]
  simp [transfer,child,amount,Poly.eval,IPoly.eval] <;> decide +kernel

/-- A nonempty opening queue and a host that checks the whole prefix.
    Both transfers have exactly the same operands. -/
def reader : Host :=
  ⟨[transfer 9],
    fun _ xs _ => if xs = [transfer 9,transfer 2] then 2 else 0,
    fun _ xs args => xs = [transfer 9,transfer 2] ∧ args = child.args⟩

theorem repeated :
    let d := sem (model Kotodama.Examples.model symbols reader) table.get
    events d .zero optional = [transfer 2,child,transfer 2] := by
  have value : quote reader = 2 := by decide +kernel
  have ok := paid Kotodama.Examples.model reader ⟨rfl,rfl⟩ (by rw [value]; decide)
  simpa only [value] using ok

/-- The first payment and view alone can pass admission while no second
    payment is queued. Dropping the nonzero guard changes validity. -/
theorem missing_guard : ¬ Valid {claim with assumptions := [2]} := by
  intro valid
  let zeroReply : Host := ⟨[],fun _ _ _ => 0,fun _ _ _ => True⟩
  let witness := model Kotodama.Examples.model symbols zeroReply
  let d := sem witness table.get
  have fit : Fits (model Kotodama.Examples.model symbols zeroReply) table d :=
    fits_sem _ (by decide +kernel)
  obtain ⟨guard,_,test,_⟩ := setup fit
  have goal : (d 9).prop .zero := by
    apply valid witness .zero
    intro i hi
    have : i = 2 := List.mem_singleton.mp hi
    exact this ▸ guard.mpr True.intro
  have eq := (literal fit .zero second optional (goal := 9) (by decide +kernel)).mp goal
  have zero := test.mpr (show quote zeroReply = 0 from rfl)
  simp only [optional,events,if_pos zero] at eq
  have sizes := congrArg List.length eq
  simp [second,events] at sizes

theorem rejected (cert : Certificate) :
    check {claim with assumptions := [2]} cert = false := by
  cases verdict : check {claim with assumptions := [2]} cert
  · rfl
  · exact False.elim (missing_guard (check_sound _ _ verdict))

end Example

end QueueTrace

end SoraSwap.Comparison

open Lean in
run_elab do
  for thm in #[`SoraSwap.Comparison.QueueTrace.unique,
      `SoraSwap.Comparison.QueueTrace.recover,
      `SoraSwap.Comparison.QueueTrace.encoding,
      `SoraSwap.Comparison.QueueTrace.equality,
      `SoraSwap.Comparison.QueueTrace.predicate,
      `SoraSwap.Comparison.QueueTrace.result,
      `SoraSwap.Comparison.QueueTrace.inputs,
      `SoraSwap.Comparison.QueueTrace.literal,
      `SoraSwap.Comparison.QueueTrace.pairwise,
      `SoraSwap.Comparison.QueueTrace.replay,
      `SoraSwap.Comparison.QueueTrace.Example.checked,
      `SoraSwap.Comparison.QueueTrace.Example.compared,
      `SoraSwap.Comparison.QueueTrace.Example.setup,
      `SoraSwap.Comparison.QueueTrace.Example.paid,
      `SoraSwap.Comparison.QueueTrace.Example.repeated,
      `SoraSwap.Comparison.QueueTrace.Example.missing_guard,
      `SoraSwap.Comparison.QueueTrace.Example.rejected,
      `SoraSwap.Comparison.Batches.partition, `SoraSwap.Comparison.Batches.exact_bytes,
      `SoraSwap.Comparison.Batches.accepts_iff, `SoraSwap.Comparison.Batches.sound,
      `SoraSwap.Comparison.replay, `SoraSwap.Comparison.Guarded.apply_bounds,
      `SoraSwap.Comparison.ShortCircuit.suffix, `SoraSwap.Comparison.ShortCircuit.exclude,
      `SoraSwap.Comparison.ShortCircuit.partial_control,
      `SoraSwap.Comparison.Success.replay, `SoraSwap.Comparison.Success.support,
      `SoraSwap.Comparison.Success.propagation, `SoraSwap.Comparison.Success.incompatible,
      `SoraSwap.Comparison.Success.returns, `SoraSwap.Comparison.Success.earlier,
      `SoraSwap.Comparison.Success.missing_control,
      `SoraSwap.Comparison.Clause.excluded, `SoraSwap.Comparison.Clause.correct,
      `SoraSwap.Comparison.Clause.controls, `SoraSwap.Comparison.Clause.polarity,
      `SoraSwap.Comparison.Guarded.missing_guard, `SoraSwap.Comparison.Grouped.Pair.replay,
      `SoraSwap.Comparison.Grouped.Pair.selection, `SoraSwap.Comparison.Grouped.direct,
      `SoraSwap.Comparison.Grouped.resolve, `SoraSwap.Comparison.Grouped.impossible_pair,
      `SoraSwap.Comparison.Grouped.branches, `SoraSwap.Comparison.Grouped.Example.any_placement,
      `SoraSwap.Comparison.Grouped.Example.joined_pair,
      `SoraSwap.Comparison.Grouped.Example.not_covered,
      `SoraSwap.Comparison.Grouped.Example.no_certificate,
      `SoraSwap.Comparison.Scratch.marked, `SoraSwap.Comparison.Scratch.read_cases,
      `SoraSwap.Comparison.Scratch.overwrite, `SoraSwap.Comparison.Scratch.read_back,
      `SoraSwap.Comparison.Scratch.blocked, `SoraSwap.Comparison.Scratch.exact_trace,
      `SoraSwap.Comparison.Scratch.one_sided,
      `SoraSwap.Comparison.RemoveJoin.membership, `SoraSwap.Comparison.RemoveJoin.column,
      `SoraSwap.Comparison.RemoveJoin.state, `SoraSwap.Comparison.RemoveJoin.subsequent_read,
      `SoraSwap.Comparison.RemoveJoin.resume, `SoraSwap.Comparison.RemoveJoin.absent_control,
      `SoraSwap.Comparison.LedgerJoin.select, `SoraSwap.Comparison.LedgerJoin.scalar,
      `SoraSwap.Comparison.LedgerJoin.column, `SoraSwap.Comparison.LedgerJoin.state,
      `SoraSwap.Comparison.LedgerJoin.opposite, `SoraSwap.Comparison.LedgerJoin.expands,
      `SoraSwap.Comparison.LedgerJoin.junction, `SoraSwap.Comparison.LedgerJoin.implication,
      `SoraSwap.Comparison.LedgerJoin.cons, `SoraSwap.Comparison.LedgerJoin.suffix,
      `SoraSwap.Comparison.LedgerJoin.append, `SoraSwap.Comparison.LedgerJoin.facts,
      `SoraSwap.Comparison.LedgerJoin.resume, `SoraSwap.Comparison.LedgerJoin.branches,
      `SoraSwap.Comparison.LedgerJoin.dispatch, `SoraSwap.Comparison.LedgerJoin.dispatch_control,
      `SoraSwap.Comparison.LedgerJoin.Example.shape, `SoraSwap.Comparison.LedgerJoin.Example.outcome,
      `SoraSwap.Comparison.LedgerJoin.Example.inactive_control,
      `SoraSwap.Comparison.LedgerJoin.Example.path_control,
      `SoraSwap.Comparison.LedgerJoin.Example.queue_control] do
    for ax in ← collectAxioms thm do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {thm}"
  logInfo "Checked propositional proof reuse against Kotodama semantics"

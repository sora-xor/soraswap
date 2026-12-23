/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Kotodama

/-!
Reuse of checked implications during streamed bytecode comparison.

One comparison aspect has a shared formula table and a transcript of
kernel-checked implications. The recent index can propose a proof from
that transcript. Only the exact goal and actual premises of the current
attempt can justify a hit. The full path can contain more premises.

The correspondence between Rust formula IDs and the Kotodama table,
the original path enumeration and the classification of attempts are
external. The results below use Kotodama's model semantics directly.
-/

set_option autoImplicit false

namespace SoraSwap.ComparisonSupport

open Kotodama

structure Arena where
  nodes : Tree Node
  size : Nat

structure Query where
  facts : List Nat
  goal : Nat
  deriving DecidableEq

def Arena.claim (a : Arena) (q : Query) : Obligation :=
  ⟨a.nodes, a.size, q.facts, q.goal⟩

/-- New nodes may be appended, preserving the entire old table prefix. -/
def Arena.Extends (new old : Arena) : Prop :=
  old.size ≤ new.size ∧ ∀ i, i < old.size → old.nodes.get i = new.nodes.get i

theorem Arena.same (a : Arena) : a.Extends a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Arena.Extends.trans {a b d : Arena} (grow : d.Extends b) (prior : b.Extends a) :
    d.Extends a :=
  ⟨Nat.le_trans prior.1 grow.1,
   fun i hi => (prior.2 i hi).trans (grow.2 i (Nat.lt_of_lt_of_le hi prior.1))⟩

/-- Premises are tested by membership. One occurrence supplies every copy. -/
def Query.covers (support request : Query) : Bool :=
  support.goal == request.goal && support.facts.all request.facts.contains

variable {a b : Arena} {p q r : Query} {c : Certificate}

theorem covers_iff : p.covers q = true ↔
    p.goal = q.goal ∧ ∀ i ∈ p.facts, i ∈ q.facts := by
  simp [Query.covers, List.all_eq_true]

theorem covers_trans (h : p.covers q) (k : q.covers r) : p.covers r := by
  obtain ⟨eq, sub⟩ := covers_iff.mp h
  obtain ⟨eq', sub'⟩ := covers_iff.mp k
  exact covers_iff.mpr ⟨eq.trans eq', fun i hi => sub' i (sub i hi)⟩

theorem order_and_duplicates {xs ys : List Nat}
    (left : xs.Perm p.facts.eraseDups) (right : ys.Perm q.facts.eraseDups) :
    ({p with facts := xs} : Query).covers {q with facts := ys} = true ↔
      p.covers q = true := by
  simp only [covers_iff, left.mem_iff, right.mem_iff, List.mem_eraseDups]

theorem weaken (proof : Valid (a.claim p)) (hit : p.covers q) :
    Valid (a.claim q) := by
  obtain ⟨eq, sub⟩ := covers_iff.mp hit
  intro M ρ facts
  have yes := proof M ρ fun i h => facts i (sub i h)
  simp only [Arena.claim, eq] at yes
  exact yes

/-- The bounds needed for extension follow from the certificate checker. -/
theorem checked_bounds (ok : check (a.claim p) c = true) :
    p.goal < a.size ∧ ∀ i ∈ p.facts, i < a.size := by
  simp only [check, Arena.claim] at ok
  obtain ⟨_, ok⟩ := ok_bif ok
  obtain ⟨_, ok⟩ := ok_bif ok
  obtain ⟨hs, ok⟩ := ok_bif ok
  obtain ⟨hg, _⟩ := ok_bif ok
  exact ⟨blt_iff.mp hg, fun i h => blt_iff.mp ((allB_iff ..).mp hs i h)⟩

/-- A checked certificate supplies a proof in the original arena or
    in any extension with stable IDs. No certificate is checked against
    a different table by this rule. -/
theorem reuse (ok : check (a.claim p) c = true) (stable : b.Extends a)
    (hit : p.covers q) : Valid (b.claim q) := by
  apply weaken (p := p) _ hit
  obtain ⟨goal, bounds⟩ := checked_bounds ok
  intro M ρ facts
  change (sem M b.nodes.get p.goal).prop ρ
  rw [← sem_congr M stable.2 goal]
  apply check_sound _ _ ok M ρ
  intro i h
  change (sem M a.nodes.get i).prop ρ
  rw [sem_congr M stable.2 (bounds i h)]
  exact facts i h

/-- Search may propose any subset of used premises. The same certificate
    must pass on that subset before it becomes a reusable implication. -/
noncomputable def retained (a : Arena) (q : Query) (used : List Nat) (c : Certificate) :=
  let short := {q with facts := q.facts.filter used.contains}
  if check (a.claim short) c then short else q

theorem retained_checked (ok : check (a.claim q) c = true) (used : List Nat) :
    check (a.claim (retained a q used c)) c = true ∧ (retained a q used c).covers q := by
  unfold retained
  dsimp only
  split
  · rename_i pass
    exact ⟨pass, covers_iff.mpr ⟨rfl, fun _ h => (List.mem_filter.mp h).1⟩⟩
  · exact ⟨ok, covers_iff.mpr ⟨rfl, fun _ h => h⟩⟩

/-- Most recent first. The transcript can contain duplicate checked
    queries since exact membership is the only operation on it. -/
structure Cache where
  seen : List Query := []
  recent : List Query := []

/-- The certificate was accepted at some previous snapshot. Growth can
    change the checker's auxiliary table, so keep the original witness. -/
def Origin (a : Arena) (q : Query) : Prop :=
  ∃ old : Arena, a.Extends old ∧ ∃ c, check (old.claim q) c = true

def Cache.Recorded (a : Arena) (s : Cache) : Prop :=
  (∀ q ∈ s.seen, Origin a q) ∧
  (∀ q ∈ s.recent, q ∈ s.seen) ∧ s.recent.length ≤ 16

def Cache.remember (s : Cache) (index : Bool) (p : Query) : Cache :=
  ⟨p :: s.seen, if index && p.facts.length ≤ 512 then (p :: s.recent).take 16 else s.recent⟩

def Cache.hit (s : Cache) (index : Bool) (q : Query) : Bool :=
  s.seen.contains q || (index && s.recent.any fun p => p.covers q)

variable {s t : Cache}

theorem extend_recorded (inv : Cache.Recorded a s) (grow : b.Extends a) :
    Cache.Recorded b s := by
  refine ⟨?_, inv.2⟩
  intro q h
  obtain ⟨old, stable, accepted⟩ := inv.1 q h
  exact ⟨old, grow.trans stable, accepted⟩

theorem remember_recorded (inv : Cache.Recorded a s) (ok : check (a.claim p) c = true)
    (index : Bool) : Cache.Recorded a (s.remember index p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨a, a.same, c, ok⟩
    · exact inv.1 _ old
  · intro q h
    simp only [Cache.remember] at h
    split at h
    · rcases List.mem_cons.mp (List.mem_of_mem_take h) with same | old
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons.mpr (.inr (inv.2.1 q old))
    · exact List.mem_cons.mpr (.inr (inv.2.1 q h))
  · simp only [Cache.remember]
    split
    · exact List.length_take_le _ _
    · exact inv.2.2

theorem hit_checked {index : Bool} (inv : Cache.Recorded a s) (hit : s.hit index q) :
    ∃ p ∈ s.seen, p.covers q ∧ Origin a p := by
  simp only [Cache.hit, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    List.any_eq_true] at hit
  rcases hit with exactHit | ⟨_, p, mem, sub⟩
  · exact ⟨q, exactHit, covers_iff.mpr ⟨rfl, fun _ h => h⟩, inv.1 _ exactHit⟩
  · have here := inv.2.1 p mem
    exact ⟨p, here, sub, inv.1 _ here⟩

/-- One successful attempt per requested path. A fallback uses its full
    query as the attempt. Failed hints add nothing to the transcript. -/
structure Job where
  attempt : Query
  path : Query
  trackRows : Bool
  fresh : Option (List Nat × Certificate)

def Job.index (j : Job) : Bool := j.trackRows && j.attempt.facts.length ≥ 64

noncomputable def step (a : Arena) (s : Cache) (j : Job) : Option Cache :=
  if j.attempt.covers j.path then
    match j.fresh with
    | none => if s.hit j.index j.attempt then some s else none
    | some (used, c) =>
      if check (a.claim j.attempt) c then
        some (s.remember j.index (retained a j.attempt used c))
      else none
  else none

def Job.Justified (a : Arena) (j : Job) : Prop :=
  ∀ b : Arena, b.Extends a → Valid (b.claim j.attempt) ∧ Valid (b.claim j.path)

theorem step_sound {j : Job} (inv : Cache.Recorded a s) (pass : step a s j = some t) :
    Cache.Recorded a t ∧ j.Justified a := by
  unfold step at pass
  split at pass <;> try contradiction
  rename_i subset
  split at pass
  · split at pass <;> try contradiction
    rename_i hit
    obtain ⟨p, _, sub, old, stable, c, ok⟩ := hit_checked inv hit
    cases pass
    exact ⟨inv, fun _ e =>
      ⟨reuse ok (e.trans stable) sub, reuse ok (e.trans stable) (covers_trans sub subset)⟩⟩
  · rename_i used c _
    split at pass <;> try contradiction
    rename_i checked
    cases pass
    obtain ⟨ok, sub⟩ := retained_checked checked used
    exact ⟨remember_recorded inv ok _, fun _ e =>
      ⟨reuse ok e sub, reuse ok e (covers_trans sub subset)⟩⟩

noncomputable def stream (a : Arena) (s : Cache) (batches : List (List Job)) :=
  batches.foldlM (fun cache batch => batch.foldlM (step a) cache) s

/-- Changing flush boundaries preserves the final cache and any failure. -/
theorem stream_flatten (a : Arena) (s : Cache) (bs : List (List Job)) :
    stream a s bs = bs.flatten.foldlM (step a) s := by
  unfold stream
  induction bs generalizing s with
  | nil => rfl
  | cons jobs bs ih =>
    simp only [List.foldlM_cons, List.flatten_cons, List.foldlM_append, ih]

theorem batch_sound {jobs : List Job} (inv : Cache.Recorded a s)
    (pass : jobs.foldlM (step a) s = some t) :
    Cache.Recorded a t ∧ ∀ j ∈ jobs, j.Justified a := by
  induction jobs generalizing s with
  | nil =>
    cases pass
    exact ⟨inv, by simp⟩
  | cons j js ih =>
    rw [List.foldlM_cons] at pass
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨next, yes⟩ := step_sound inv first
    obtain ⟨last, all⟩ := ih next rest
    refine ⟨last, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | later
    · exact yes
    · exact all _ later

theorem stream_sound {bs : List (List Job)} (pass : stream a {} bs = some t) :
    Cache.Recorded a t ∧ ∀ batch ∈ bs, ∀ j ∈ batch, j.Justified a := by
  rw [stream_flatten] at pass
  have init : Cache.Recorded a {} := by simp [Cache.Recorded]
  obtain ⟨last, all⟩ := batch_sound init pass
  exact ⟨last, fun batch mem _ hit => all _ (List.mem_flatten.mpr ⟨batch, mem, hit⟩)⟩

/-- Each new batch may grow its arena before checking further jobs.
    Certificates from earlier batches keep their exact original context. -/
inductive Run : Arena → Cache → List (List Job) → Arena → Cache → Prop where
  | done (a : Arena) (s : Cache) : Run a s [] a s
  | next {a b d : Arena} {s t u : Cache} {jobs : List Job} {bs : List (List Job)}
      (grow : b.Extends a) (pass : jobs.foldlM (step b) s = some t)
      (rest : Run b t bs d u) : Run a s (jobs :: bs) d u

theorem run_sound {bs : List (List Job)} (inv : Cache.Recorded a s)
    (run : Run a s bs b t) :
    b.Extends a ∧ Cache.Recorded b t ∧ ∀ j ∈ bs.flatten, j.Justified b := by
  induction run with
  | done a s => exact ⟨a.same, inv, by simp⟩
  | next grow pass _ ih =>
    obtain ⟨next, first⟩ := batch_sound (extend_recorded inv grow) pass
    obtain ⟨later, last, more⟩ := ih next
    refine ⟨later.trans grow, last, ?_⟩
    intro j h
    rw [List.flatten_cons, List.mem_append] at h
    rcases h with here | there
    · exact fun _ e => first j here _ (e.trans later)
    · exact more j there

/-! A failing pair has both p and ¬p. A shorter candidate may lack ¬p.
    The extra true premises exercise the long-scan threshold. -/
namespace Example

def table (second : Node) : Arena :=
  ⟨.node 3 (.node 1 (.leaf (.bool 0)) (.node 2 (.leaf second) (.leaf .ff))) (.leaf .tt), 4⟩

def original := table (.not 0)
def support : Query := ⟨[0, 1], 2⟩
def fallback : Query := ⟨0 :: 1 :: List.replicate 62 3, 2⟩
def other : Query := ⟨1 :: 0 :: List.replicate 62 1, 2⟩
def shorter : Query := ⟨0 :: List.replicate 63 3, 2⟩

def certificate : Certificate :=
  ⟨.leaf .tt, [], .leaf 0, .leaf .trivial, 8, .leaf [], .leaf .none,
    2, .split 0 (.hyp 1) (.hyp 0)⟩

def first : Job := ⟨fallback, fallback, true, some ([0, 1], certificate)⟩
def later (q : Query) : Job := ⟨q, q, true, none⟩

theorem trimming :
    check (original.claim fallback) certificate = true ∧
    retained original fallback [0, 1] certificate = support ∧
    retained original fallback [0] certificate = fallback := by
  decide +kernel

theorem across_batches :
    stream original {} [[first], [], [later other, later other]] =
      some ⟨[support], [support]⟩ := by
  rfl

theorem fallback_only :
    Valid (original.claim fallback) ∧ ¬Valid (original.claim shorter) ∧
    stream original {} [[first], [later shorter]] = none := by
  refine ⟨check_sound _ _ trimming.1, ?_, rfl⟩
  intro invalid
  let M := {Examples.model with bool := fun _ => True}
  apply invalid M Env.zero
  intro i h
  change i ∈ 0 :: List.replicate 63 3 at h
  simp at h
  rcases h with rfl | rfl <;> exact True.intro

/-- Matching numeric IDs alone cannot authorize cross-arena reuse. -/
theorem changed_table :
    check (original.claim support) certificate = true ∧
    ¬Valid ((table (.bool 0)).claim support) := by
  refine ⟨by decide +kernel, ?_⟩
  intro invalid
  let M := {Examples.model with bool := fun _ => True}
  apply invalid M Env.zero
  intro i h
  change i ∈ [0, 1] at h
  simp at h
  rcases h with rfl | rfl <;> exact True.intro

theorem changed_goal : support.covers {other with goal := 3} = false := by decide

end Example

end SoraSwap.ComparisonSupport

open Lean in
run_elab do
  for thm in #[`SoraSwap.ComparisonSupport.Arena.same,
      `SoraSwap.ComparisonSupport.Arena.Extends.trans,
      `SoraSwap.ComparisonSupport.covers_iff, `SoraSwap.ComparisonSupport.covers_trans,
      `SoraSwap.ComparisonSupport.order_and_duplicates, `SoraSwap.ComparisonSupport.weaken,
      `SoraSwap.ComparisonSupport.checked_bounds, `SoraSwap.ComparisonSupport.reuse,
      `SoraSwap.ComparisonSupport.retained_checked, `SoraSwap.ComparisonSupport.extend_recorded,
      `SoraSwap.ComparisonSupport.remember_recorded, `SoraSwap.ComparisonSupport.hit_checked,
      `SoraSwap.ComparisonSupport.step_sound, `SoraSwap.ComparisonSupport.stream_flatten,
      `SoraSwap.ComparisonSupport.batch_sound, `SoraSwap.ComparisonSupport.stream_sound,
      `SoraSwap.ComparisonSupport.run_sound, `SoraSwap.ComparisonSupport.Example.trimming,
      `SoraSwap.ComparisonSupport.Example.across_batches,
      `SoraSwap.ComparisonSupport.Example.fallback_only,
      `SoraSwap.ComparisonSupport.Example.changed_table,
      `SoraSwap.ComparisonSupport.Example.changed_goal] do
    for ax in ← collectAxioms thm do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {thm}"
  logInfo "Checked streamed implication reuse against Kotodama semantics"

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPath

/-!
Structural bounds apply to all successful paths, including paths with early
exits. Weights allow separate bounds on minting, burning and registration.
-/
namespace SoraSwap.AssetPath
open AssetAccess (Op)

def Code.sites (stack : List String) : Code → List Site
  | .write i k => [⟨stack,i,k⟩]
  | .seq a b | .choice a b => a.sites stack ++ b.sites stack
  | .call name b => b.sites (name :: stack)
  | .loop _ b | .upto _ b => b.sites stack
  | _ => []

def Code.bound (weight : Op → Nat) : Code → Nat
  | .write _ k => weight k
  | .seq a b => a.bound weight + b.bound weight
  | .choice a b => max (a.bound weight) (b.bound weight)
  | .call _ b => b.bound weight
  | .loop n b | .upto n b => n * b.bound weight
  | _ => 0

def Limits (valid : Site → Prop) (weight : Op → Nat) (cap : Nat) (L : Language) : Prop :=
  ∀ word f, L word f → (∀ s ∈ word, valid s) ∧ (word.map (weight ∘ Site.kind)).sum ≤ cap

variable {v : Site → Prop} {w : Op → Nat} {i j : Nat} {a b : Language}

theorem Limits.halt (f : Flow) : Limits v w i (halt f) := by
  rintro _ _ ⟨rfl,_⟩
  simp

theorem Limits.seq {k : Flow → Language} (first : Limits v w i a)
    (rest : ∀ f, Limits v w j (k f)) : Limits v w (i+j) (join a k) := by
  rintro _ out ⟨left,f,right,rfl,h,g⟩
  obtain ⟨hl,bl⟩ := first left f h
  obtain ⟨hr,br⟩ := rest f right out g
  exact ⟨fun s mem => (List.mem_append.mp mem).elim (hl s) (hr s),
    by simpa only [List.map_append,List.sum_append] using Nat.add_le_add bl br⟩

theorem Limits.alt (left : Limits v w i a) (right : Limits v w i b) :
    Limits v w i (alt a b) := fun xs f ok => ok.elim (left xs f) (right xs f)

theorem Limits.weaken (h : Limits v w i a) (le : i ≤ j) : Limits v w j a := by
  intro xs f ok
  exact ⟨(h xs f ok).1,Nat.le_trans (h xs f ok).2 le⟩

theorem Limits.resume (h : Limits v w i a) (f : Flow) : Limits v w i (resume a f) := by
  cases f <;> first | exact h | exact .halt _

theorem Limits.loop (h : Limits v w i a) (short : Bool) (n : Nat) :
    Limits v w (n*i) (iterations short a n) := by
  have r : Limits v w (n*i) (rounds short a n) := by
    induction n with
    | zero => exact .halt _
    | succ n ih =>
      rw [Nat.succ_mul,rounds]
      apply ih.seq
      apply Limits.resume
      cases short
      · exact h
      · exact (Limits.halt _).alt h
  exact r.seq (j := 0) (by intro f; cases f <;> exact .halt _)

theorem limits (stack : List String) (body : Code) (all : ∀ s ∈ body.sites stack, v s) :
    Limits v w (body.bound w) (paths stack body) := by
  induction body generalizing stack with
  | skip | ret | brk => exact .halt _
  | reject => intro _ _ bad; contradiction
  | write i op =>
    rintro _ _ ⟨rfl,_⟩
    exact ⟨all,by simp [Code.bound]⟩
  | seq a b ia ib =>
    rw [Code.sites] at all
    exact (ia stack (fun s h => all s (List.mem_append_left _ h))).seq
      (ib stack (fun s h => all s (List.mem_append_right _ h))).resume
  | choice a b ia ib =>
    rw [Code.sites] at all
    exact ((ia stack (fun s h => all s (List.mem_append_left _ h))).weaken
      (Nat.le_max_left _ _)).alt ((ib stack (fun s h => all s (List.mem_append_right _ h))).weaken
        (Nat.le_max_right _ _))
  | call name b ih =>
    apply (ih (name :: stack) all).seq (j := 0)
    intro f
    cases f with
    | next | returned => exact .halt _
    | broken => intro _ _ bad; contradiction
  | loop n _ ih => exact (ih stack all).loop false n
  | upto n _ ih => exact (ih stack all).loop true n

variable {word : List Site} {body : Code} {root : String}

theorem Runs.sites (h : Runs root body word) : ∀ s ∈ word, s ∈ body.sites [root] :=
  (limits (v := fun s => s ∈ body.sites [root]) (w := fun _ => 1)
    [] (.call root body) (fun _ mem => mem) word .next h).1

theorem Runs.cost (h : Runs root body word) (weight : Op → Nat) :
    (word.map (weight ∘ Site.kind)).sum ≤ body.bound weight :=
  (limits (v := fun _ => True) (w := weight) [] (.call root body)
    (fun _ _ => trivial) word .next h).2

theorem Runs.length (h : Runs root body word) : word.length ≤ body.bound (fun _ => 1) := by
  have size (xs : List Site) : (xs.map (fun _ => 1)).sum = xs.length := by
    induction xs <;> simp [*,Nat.add_comm]
  simpa [Function.comp_def,size] using h.cost (fun _ => 1)

def indicator (k : Op) (op : Op) : Nat := if op = k then 1 else 0

theorem Runs.count (h : Runs root body word) (k : Op) :
    (word.map Site.kind).count k ≤ body.bound (indicator k) := by
  have eq (xs : List Site) :
      (xs.map Site.kind).count k = (xs.map (indicator k ∘ Site.kind)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases e : x.kind = k <;> simp [indicator,e,Nat.add_comm] at ih ⊢
      all_goals exact ih
  rw [eq]
  exact h.cost _

end SoraSwap.AssetPath

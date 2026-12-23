/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPath

/-!
Run a partial state transition at every write in the ordered source
projection. Merge equal states with equal exits. One instance records
the entire write word, another consumes an indexed payment queue.
-/
namespace SoraSwap.SiteMachine
open AssetPath (Site Flow Code Language Parser stop either bind parseLoop parseRounds
  paths Runs resume join alt halt iterations rounds)

variable {α : Type}

abbrev Step (α : Type) := List α → Site → Option (List α)

def walk (step : Step α) (xs : List α) : List Site → Option (List α)
  | [] => some xs
  | s :: ss => (step xs s).bind fun ys => walk step ys ss

theorem append (step : Step α) (xs : List α) (p q : List Site) :
    walk step xs (p ++ q) = (walk step xs p).bind fun ys => walk step ys q := by
  induction p generalizing xs with
  | nil => rfl
  | cons s p ih => simp [walk,ih,Option.bind_assoc]

def Models (step : Step α) (p : Parser α) (L : Language) :=
  ∀ xs ys f, (ys,f) ∈ p xs ↔ ∃ w, L w f ∧ walk step xs w = some ys

variable {step : Step α} {a b : Parser α} {A B : Language}

private theorem halted (step : Step α) (f : Flow) : Models step (stop f) (halt f) := by
  intro xs ys out
  simp [stop,halt,walk,and_assoc]
  grind

private theorem rejected (step : Step α) :
    Models step (fun _ => []) (fun _ _ => False) := by
  intro xs ys out
  simp

variable [DecidableEq α]

def eval (step : Step α) (stack : List String) : Code → Parser α
  | .skip => stop .next
  | .reject => fun _ => []
  | .write i op => fun xs => ((step xs ⟨stack,i,op⟩).map (·,Flow.next)).toList
  | .seq a b => bind (eval step stack a) fun
      | .next => eval step stack b
      | f => stop f
  | .choice a b => either (eval step stack a) (eval step stack b)
  | .call name body => bind (eval step (name :: stack) body) fun
      | .next | .returned => stop .next
      | .broken => fun _ => []
  | .loop n body => parseLoop false (eval step stack body) n
  | .upto n body => parseLoop true (eval step stack body) n
  | .ret => stop .returned
  | .brk => stop .broken

theorem Models.either (first : Models step a A) (second : Models step b B) :
    Models step (either a b) (alt A B) := by
  intro xs ys f
  simp only [AssetPath.either,List.mem_eraseDups,List.mem_append,first xs ys f,second xs ys f,
    alt,or_and_right,exists_or]

theorem Models.bind {k : Flow → Parser α} {K : Flow → Language}
    (first : Models step a A) (more : ∀ f, Models step (k f) (K f)) :
    Models step (bind a k) (join A K) := by
  intro xs ys out
  simp only [AssetPath.bind,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨⟨mid,f⟩,left,right⟩
    obtain ⟨p,h,start⟩ := (first ..).mp left
    obtain ⟨q,g,last⟩ := (more f mid ys out).mp right
    exact ⟨p ++ q,⟨p,f,q,rfl,h,g⟩,by rw [append,start]; exact last⟩
  rintro ⟨_,⟨p,f,q,rfl,h,g⟩,ok⟩
  rw [append] at ok
  obtain ⟨mid,start,last⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨(mid,f),(first ..).mpr ⟨p,h,start⟩,(more f ..).mpr ⟨q,g,last⟩⟩

theorem Models.loop (body : Models step a A) (short : Bool) (n : Nat) :
    Models step (parseLoop short a n) (iterations short A n) := by
  have run : Models step (parseRounds short a n) (rounds short A n) := by
    induction n with
    | zero => exact halted _ _
    | succ n ih =>
      apply Models.bind ih
      intro f
      cases f with
      | next =>
        cases short
        · exact body
        · exact (halted _ _).either body
      | broken | returned => exact halted _ _
  apply Models.bind run
  intro f
  cases f <;> exact halted _ _

theorem model (step : Step α) (stack : List String) (body : Code) :
    Models step (eval step stack body) (paths stack body) := by
  induction body generalizing stack with
  | skip | ret | brk => exact halted _ _
  | reject => exact rejected _
  | write i op =>
    intro xs ys out
    cases h : step xs ⟨stack,i,op⟩ <;> simp [eval,paths,walk,h,eq_comm,and_comm]
  | seq a b ia ib =>
    apply Models.bind (ia stack)
    intro f
    cases f <;> first | exact ib stack | exact halted _ _
  | choice a b ia ib => exact (ia stack).either (ib stack)
  | call target body ih =>
    apply Models.bind (ih (target :: stack))
    intro f
    cases f <;> first | exact halted _ _ | exact rejected _
  | loop n _ ih => exact (ih stack).loop false n
  | upto n _ ih => exact (ih stack).loop true n

def consume (step : Step α) (root : String) (body : Code) (xs : List α) :=
  decide (([],Flow.next) ∈ eval step [] (.call root body) xs)

theorem consume_iff (step : Step α) (root : String) (body : Code) (xs : List α) :
    consume step root body xs = true ↔ ∃ w, Runs root body w ∧ walk step xs w = some [] := by
  rw [consume,decide_eq_true_eq,model step [] (.call root body) xs [] .next]
  rfl

def record : Step Site := fun xs s => some (xs ++ [s])

theorem recorded (xs w : List Site) : walk record xs w = some (xs ++ w) := by
  induction w generalizing xs with
  | nil => simp [walk]
  | cons a w ih => simp [walk,record,ih]

def words (root : String) (body : Code) :=
  ((eval record [] (.call root body) []).filterMap fun p =>
    if p.2 = .next then some p.1 else none).eraseDups

theorem words_iff (root : String) (body : Code) (w : List Site) :
    w ∈ words root body ↔ Runs root body w := by
  rw [words,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨⟨xs,f⟩,mem,eq⟩
    split at eq
    · rename_i next
      cases eq
      change f = .next at next
      subst f
      obtain ⟨p,run,hit⟩ := (model ..).mp mem
      rw [recorded,List.nil_append,Option.some.injEq] at hit
      exact hit ▸ run
    contradiction
  intro run
  exact ⟨(w,.next),(model ..).mpr ⟨w,run,recorded [] w⟩,rfl⟩

theorem nodup {β : Type} [BEq β] [LawfulBEq β] (xs : List β) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,nodup _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem distinct (root : String) (body : Code) : (words root body).Nodup :=
  by unfold words; apply nodup

end SoraSwap.SiteMachine

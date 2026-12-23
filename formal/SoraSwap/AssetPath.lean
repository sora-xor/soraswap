/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetTrace

/-!
Ordered principal effects. Guards select an arm, but their truth values
are abstract. A return exits its own function, and a break exits its own
loop. The input projection retains only calls that can write principal.
-/
namespace SoraSwap.AssetPath

open AssetAccess (Op)

/-- The nearest writer comes first in the call stack. The ordinal is
    zero based among the direct write sites of that function. -/
structure Site where
  stack : List String
  ordinal : Nat
  kind : Op
  deriving DecidableEq

inductive Flow where
  | next | returned | broken
  deriving DecidableEq

inductive Code where
  | skip
  | reject
  | write (ordinal : Nat) (kind : Op)
  | seq (first rest : Code)
  | choice (yes no : Code)
  | call (target : String) (body : Code)
  | loop (count : Nat) (body : Code)
  | upto (limit : Nat) (body : Code)
  | ret
  | brk

/-- A path is a word of labelled write sites and a control outcome. -/
abbrev Language := List Site → Flow → Prop

def halt (s : Flow) : Language := fun word out => word = [] ∧ out = s

def join (a : Language) (b : Flow → Language) : Language := fun word out =>
  ∃ x f y, word = x ++ y ∧ a x f ∧ b f y out

def alt (a b : Language) : Language := fun word out => a word out ∨ b word out

def resume (b : Language) : Flow → Language
  | .next => b
  | f => halt f

def leave : Flow → Language
  | .next | .returned => halt .next
  | .broken => fun _ _ => False

def finish : Flow → Language
  | .broken | .next => halt .next
  | .returned => halt .returned

/-- Keep break distinct from normal completion through the last round.
    A shorter collection can stop before the next iteration. -/
def rounds (short : Bool) (body : Language) : Nat → Language
  | 0 => halt .next
  | n+1 => join (rounds short body n)
      (resume (if short then alt (halt .broken) body else body))

def iterations (short : Bool) (body : Language) (n : Nat) : Language :=
  join (rounds short body n) finish

def paths (stack : List String) : Code → Language
  | .skip => halt .next
  | .reject => fun _ _ => False
  | .write i op => fun word out => word = [⟨stack,i,op⟩] ∧ out = .next
  | .seq a b => join (paths stack a) (resume (paths stack b))
  | .choice a b => alt (paths stack a) (paths stack b)
  | .call name body => join (paths (name :: stack) body) leave
  | .loop n body => iterations false (paths stack body) n
  | .upto n body => iterations true (paths stack body) n
  | .ret => halt .returned
  | .brk => halt .broken

def Runs (root : String) (body : Code) (word : List Site) : Prop :=
  paths [] (.call root body) word .next

section Check
variable {α : Type} [DecidableEq α]

/-- A result retains the unconsumed suffix and the exit signal.
    Equal results from different paths need only be explored once. -/
abbrev Parser (α : Type) := List α → List (List α × Flow)

def stop (s : Flow) : Parser α := fun xs => [(xs,s)]

def bind (a : Parser α) (b : Flow → Parser α) : Parser α := fun xs =>
  ((a xs).flatMap fun r => b r.2 r.1).eraseDups

def either (a b : Parser α) : Parser α := fun xs => (a xs ++ b xs).eraseDups

/-- Merge equal suffixes at each round before taking the next step. -/
def parseRounds (short : Bool) (body : Parser α) : Nat → Parser α
  | 0 => stop .next
  | n+1 => bind (parseRounds short body n) fun
      | .next => if short then either (stop .broken) body else body
      | f => stop f

def parseLoop (short : Bool) (body : Parser α) (n : Nat) : Parser α :=
  bind (parseRounds short body n) fun
    | .broken | .next => stop .next
    | .returned => stop .returned

def parse (label : Site → α) (stack : List String) : Code → Parser α
  | .skip => stop .next
  | .reject => fun _ => []
  | .write i op => fun
    | [] => []
    | x :: xs => if label ⟨stack,i,op⟩ = x then [(xs,.next)] else []
  | .seq a b => bind (parse label stack a) fun
    | .next => parse label stack b
    | f => stop f
  | .choice a b => either (parse label stack a) (parse label stack b)
  | .call name body => bind (parse label (name :: stack) body) fun
    | .next | .returned => stop .next
    | .broken => fun _ => []
  | .loop count body => parseLoop false (parse label stack body) count
  | .upto limit body => parseLoop true (parse label stack body) limit
  | .ret => stop .returned
  | .brk => stop .broken

def accepts (label : Site → α) (root : String) (body : Code) (xs : List α) : Bool :=
  decide (([],Flow.next) ∈ parse label [] (.call root body) xs)

variable {label : Site → α} {a b : Parser α} {A B : Language}

def Recognizes (label : Site → α) (p : Parser α) (L : Language) :=
  ∀ xs tail f, (tail,f) ∈ p xs ↔ ∃ word, L word f ∧ xs = word.map label ++ tail

omit [DecidableEq α] in
private theorem halted (label : Site → α) (f : Flow) :
    Recognizes label (stop f) (halt f) := by
  intro xs tail out
  simp [stop,halt,eq_comm,and_comm]

omit [DecidableEq α] in
private theorem rejected (label : Site → α) :
    Recognizes label (fun _ => []) (fun _ _ => False) := by
  intro xs tail out
  simp

theorem Recognizes.either (first : Recognizes label a A) (second : Recognizes label b B) :
    Recognizes label (either a b) (alt A B) := by
  intro xs tail out
  simp only [AssetPath.either,List.mem_eraseDups,List.mem_append,first xs tail out,second xs tail out,alt]
  constructor
  · rintro (⟨w,h,eq⟩ | ⟨w,h,eq⟩)
    · exact ⟨w,.inl h,eq⟩
    · exact ⟨w,.inr h,eq⟩
  · rintro ⟨w,h | h,eq⟩
    · exact .inl ⟨w,h,eq⟩
    · exact .inr ⟨w,h,eq⟩

theorem Recognizes.bind {k : Flow → Parser α} {K : Flow → Language}
    (first : Recognizes label a A) (more : ∀ f, Recognizes label (k f) (K f)) :
    Recognizes label (bind a k) (join A K) := by
  intro xs tail out
  simp only [AssetPath.bind,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨⟨mid,f⟩,left,right⟩
    obtain ⟨p,h,rfl⟩ := (first ..).mp left
    obtain ⟨q,g,rfl⟩ := (more f mid tail out).mp right
    exact ⟨p ++ q,⟨p,f,q,rfl,h,g⟩,by simp⟩
  · rintro ⟨_,⟨p,f,q,rfl,h,g⟩,rfl⟩
    refine ⟨(q.map label ++ tail,f),(first ..).mpr ⟨p,h,?_⟩,(more f ..).mpr ⟨q,g,rfl⟩⟩
    simp

theorem Recognizes.loop (body : Recognizes label a A) (short : Bool) (n : Nat) :
    Recognizes label (parseLoop short a n) (iterations short A n) := by
  have step : Recognizes label (parseRounds short a n) (rounds short A n) := by
    induction n with
    | zero => exact halted _ _
    | succ n ih =>
      apply Recognizes.bind ih
      intro f
      cases f with
      | next =>
        cases short
        · exact body
        · exact (halted _ _).either body
      | broken | returned => exact halted _ _
  apply Recognizes.bind step
  intro f
  cases f <;> exact halted _ _

theorem parser (label : Site → α) (stack : List String) (body : Code) :
    Recognizes label (parse label stack body) (paths stack body) := by
  induction body generalizing stack with
  | skip | ret | brk => exact halted _ _
  | reject => exact rejected _
  | write i op =>
    intro xs tail f
    cases xs with
    | nil => simp [parse,paths]
    | cons x xs =>
      by_cases eq : label ⟨stack,i,op⟩ = x
      · subst x; simp [parse,paths,and_comm,eq_comm]
      · simp [parse,paths,eq,Ne.symm eq]
  | seq a b ia ib =>
    apply Recognizes.bind (ia stack)
    intro f
    cases f <;> first | exact ib stack | exact halted _ _
  | choice a b ia ib => exact (ia stack).either (ib stack)
  | call target body ih =>
    apply Recognizes.bind (ih (target :: stack))
    intro f
    cases f <;> first | exact halted _ _ | exact rejected _
  | loop n _ ih => exact (ih stack).loop false n
  | upto n _ ih => exact (ih stack).loop true n

theorem accepts_iff (label : Site → α) (root : String) (body : Code) (xs : List α) :
    accepts label root body xs = true ↔ ∃ word, Runs root body word ∧ xs = word.map label := by
  rw [accepts,decide_eq_true_eq,parser label [] (.call root body) xs [] .next]
  simp only [List.append_nil,Runs]

theorem exact_sites (root : String) (body : Code) (xs : List Site) :
    accepts id root body xs = true ↔ Runs root body xs := by
  simp [accepts_iff]

end Check

end SoraSwap.AssetPath

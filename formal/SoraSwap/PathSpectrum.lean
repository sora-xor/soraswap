/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathIntervals

/-!
Exact instruction counts by control outcome. Keep returns and breaks
separate until crossing their own function or loop boundary.
-/
namespace SoraSwap.PathSpectrum
open AssetPath (Site Flow Language Code Runs)
open PathIntervals (Ranges Has point union combine)

abbrev Counts := Flow → Ranges

def stop (atFlow : Flow) (n : Nat) : Counts :=
  fun f => if f = atFlow then point n else []

def choice (a b : Counts) : Counts := fun f => union (a f) (b f)

def link (a : Counts) (b : Flow → Counts) : Counts := fun out =>
  union (combine (a .next) (b .next out))
    (union (combine (a .returned) (b .returned out)) (combine (a .broken) (b .broken out)))

def resume (b : Counts) : Flow → Counts
  | .next => b
  | f => stop f 0

def leave : Flow → Counts
  | .next | .returned => stop .next 0
  | .broken => fun _ => []

def finish : Flow → Counts
  | .broken | .next => stop .next 0
  | .returned => stop .returned 0

/-- Store all three exits before repeating a loop. Otherwise evaluating
    the function at one exit recursively reevaluates all preceding rounds. -/
structure Exits where
  normal : Ranges
  returned : Ranges
  broken : Ranges

def pack (a : Counts) : Exits := ⟨a .next,a .returned,a .broken⟩

def Exits.get (x : Exits) : Counts
  | .next => x.normal
  | .returned => x.returned
  | .broken => x.broken

theorem get_pack (a : Counts) : (pack a).get = a := by
  funext f
  cases f <;> rfl

def rounds (short : Bool) (body : Counts) : Nat → Exits
  | 0 => pack (stop .next 0)
  | n+1 => pack (link (rounds short body n).get
      (resume (if short then choice (stop .broken 0) body else body)))

def scan : Code → Exits
  | .skip => pack (stop .next 0)
  | .reject => pack (fun _ => [])
  | .write _ _ => pack (stop .next 1)
  | .seq a b => pack (link (scan a).get (resume (scan b).get))
  | .choice a b => pack (choice (scan a).get (scan b).get)
  | .call _ b => pack (link (scan b).get leave)
  | .loop n b => pack (link (rounds false (scan b).get n).get finish)
  | .upto n b => pack (link (rounds true (scan b).get n).get finish)
  | .ret => pack (stop .returned 0)
  | .brk => pack (stop .broken 0)

def Precise (counts : Counts) (lang : Language) : Prop :=
  ∀ n f, Has (counts f) n ↔ ∃ word, lang word f ∧ word.length = n

variable {a b : Counts} {A B : Language} {n : Nat} {out : Flow}

theorem stop_iff {f : Flow} {i : Nat} :
    Has (stop f i out) n ↔ out = f ∧ n = i := by
  unfold stop
  split <;> simp_all [PathIntervals.singleton]
  simp [Has]

theorem Precise.halt (f : Flow) : Precise (stop f 0) (AssetPath.halt f) := by
  intro n out
  simp [stop_iff,AssetPath.halt,and_assoc,eq_comm (a := n)]

theorem impossible : Precise (fun _ => []) (fun _ _ => False) := by
  simp [Precise,Has]

theorem Precise.choice (left : Precise a A) (right : Precise b B) :
    Precise (choice a b) (AssetPath.alt A B) := by
  intro n out
  rw [PathSpectrum.choice,PathIntervals.either,left,right]
  simp [AssetPath.alt,or_and_right,exists_or]

theorem link_iff {k : Flow → Counts} :
    Has (link a k out) n ↔ ∃ f i j, n = i+j ∧ Has (a f) i ∧ Has (k f out) j := by
  rw [link,PathIntervals.either,PathIntervals.either,PathIntervals.total,PathIntervals.total,
    PathIntervals.total]
  constructor
  · rintro (h|h|h)
    · exact ⟨.next,h⟩
    · exact ⟨.returned,h⟩
    · exact ⟨.broken,h⟩
  rintro ⟨_|_|_,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem Precise.link {k : Flow → Counts} {K : Flow → Language}
    (left : Precise a A) (right : ∀ f, Precise (k f) (K f)) :
    Precise (link a k) (AssetPath.join A K) := by
  intro n out
  rw [link_iff]
  constructor
  · rintro ⟨f,i,j,rfl,h,g⟩
    obtain ⟨x,hx,rfl⟩ := (left i f).mp h
    obtain ⟨y,gy,rfl⟩ := (right f j out).mp g
    exact ⟨x ++ y,⟨x,f,y,rfl,hx,gy⟩,List.length_append⟩
  rintro ⟨_,⟨x,f,y,rfl,h,g⟩,rfl⟩
  exact ⟨f,x.length,y.length,List.length_append,(left _ f).mpr ⟨x,h,rfl⟩,
    (right f _ out).mpr ⟨y,g,rfl⟩⟩

theorem Precise.resume (h : Precise a A) (f : Flow) :
    Precise (resume a f) (AssetPath.resume A f) := by
  cases f <;> first | exact h | exact .halt _

theorem Precise.loop (h : Precise a A) (short : Bool) (n : Nat) :
    Precise (PathSpectrum.link (rounds short a n).get finish) (AssetPath.iterations short A n) := by
  have r : Precise (rounds short a n).get (AssetPath.rounds short A n) := by
    induction n with
    | zero => rw [rounds,get_pack]; exact .halt _
    | succ n ih =>
      rw [rounds,get_pack,AssetPath.rounds]
      apply ih.link
      apply Precise.resume
      cases short
      · exact h
      · exact (Precise.halt _).choice h
  unfold AssetPath.iterations
  apply r.link
  intro f
  cases f <;> exact .halt _

theorem exactScan (stack : List String) (body : Code) :
    Precise (scan body).get (AssetPath.paths stack body) := by
  induction body generalizing stack <;> rw [scan,get_pack]
  case skip => exact .halt _
  case ret => exact .halt _
  case brk => exact .halt _
  case reject => exact impossible
  case write i op =>
    intro n out
    simp [stop_iff,AssetPath.paths,and_assoc,eq_comm (a := n)]
  case seq a b ia ib => exact (ia stack).link (ib stack).resume
  case choice a b ia ib => exact (ia stack).choice (ib stack)
  case call name b ih =>
    apply (ih (name :: stack)).link
    intro f
    cases f <;> first | exact .halt _ | exact impossible
  case loop n _ ih => exact (ih stack).loop false n
  case upto n _ ih => exact (ih stack).loop true n

def sizes (body : Code) : Ranges := (scan (.call "" body)).get .next

theorem sizes_iff (root : String) (body : Code) (n : Nat) :
    Has (sizes body) n ↔ ∃ word, Runs root body word ∧ word.length = n :=
  exactScan [] (.call root body) n .next

end SoraSwap.PathSpectrum

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagBoundary

/-! Derive the previous state of each reused VM from its own operation
trace, keeping the old image and new program attached to the same call. -/
namespace SoraSwap.CodeC10TagTree
open CodeC10TagBoundary (Past Derived Alike restore restored)
open CodeC10ScrubTree (Request Plan Related Equivalent)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ScrubHistory (Visible)
open CodeC10Bitmap (Byte)
open CodeC10OwnerTree (Policy)

structure Job where
  source : Past
  program : Seed
  finish : Bool

inductive Call where
  | child (name : String) (job : Job) (inside : List Call)

structure Batch where
  root : Job
  calls : List Call

def request (j : Job) : Option Request := do
  let s ← restore j.source
  return ⟨s,j.program,j.finish⟩

def branches : List Call → Option (List CodeC10ScrubTree.Branch)
  | [] => some []
  | .child name job calls::rest => do
    let r ← request job
    let xs ← branches calls
    let ys ← branches rest
    return .child name r xs::ys

def capture (a : Batch) : Option Plan := do
  let r ← request a.root
  let xs ← branches a.calls
  return ⟨r,xs⟩

def Recorded (j : Job) (r : Request) :=
  Derived j.source r.vm ∧ r.program = j.program ∧ r.finish = j.finish

inductive Traced : List Call → List CodeC10ScrubTree.Branch → Prop where
  | nil : Traced [] []
  | cons {name j sub rest r xs ys} :
      Recorded j r → Traced sub xs → Traced rest ys →
      Traced (.child name j sub::rest) (.child name r xs::ys)

def Captured (a : Batch) (p : Plan) := Recorded a.root p.root ∧ Traced a.calls p.branches

def Matched (j k : Job) :=
  Alike j.source k.source ∧ j.program = k.program ∧ j.finish = k.finish

inductive Paired : List Call → List Call → Prop where
  | nil : Paired [] []
  | cons {name j k l r xs ys} :
      Matched j k → Paired l r → Paired xs ys →
      Paired (.child name j l::xs) (.child name k r::ys)

def Aligned (a b : Batch) := Matched a.root b.root ∧ Paired a.calls b.calls

variable {j k : Job} {r : Request} {a b : Batch} {p : Plan} {policy : Policy}
    {xs ys : List Call} {bs : List CodeC10ScrubTree.Branch}

theorem recorded : request j = some r ↔ Recorded j r := by
  cases r
  simp only [request,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    Request.mk.injEq,Recorded,restored]
  constructor
  · rintro ⟨_,ok,rfl,rfl,rfl⟩
    exact ⟨ok,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨_,ok,rfl,rfl,rfl⟩

theorem traced : branches xs = some bs ↔ Traced xs bs := by
  constructor
  · induction xs using branches.induct generalizing bs with
    | case1 =>
      intro h
      rw [branches] at h
      cases Option.some.inj h
      exact .nil
    | case2 name job sub rest inner tail =>
      simp only [branches,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
      rintro ⟨_,go,_,inside,_,last,rfl⟩
      exact .cons (recorded.mp go) (inner inside) (tail last)
  · intro h
    induction h with
    | nil => rw [branches]
    | cons ok _ _ inner tail =>
      simp only [branches,recorded.mpr ok,inner,tail,bind,pure,Option.bind_some]

theorem captured : capture a = some p ↔ Captured a p := by
  cases p
  simp only [capture,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    Plan.mk.injEq,Captured,recorded,traced]
  constructor
  · rintro ⟨_,ok,_,seen,rfl,rfl⟩
    exact ⟨ok,seen⟩
  · rintro ⟨ok,seen⟩
    exact ⟨_,ok,_,seen,rfl,rfl⟩

private theorem bindBoth {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {l r : Option α} {f g : α → Option β}
    (eq : Option.Rel R l r) (step : ∀ x y, R x y → Option.Rel S (f x) (g y)) :
    Option.Rel S (l.bind f) (r.bind g) := by
  cases eq with
  | none => exact .none
  | some h => exact step _ _ h

theorem matched (h : Matched j k) : Option.Rel Related (request j) (request k) := by
  unfold request
  exact bindBoth (CodeC10TagBoundary.together h.1) fun _ _ eq => .some ⟨eq,h.2.1,h.2.2⟩

theorem paired (h : Paired xs ys) :
    Option.Rel CodeC10ScrubTree.Parallel (branches xs) (branches ys) := by
  induction h with
  | nil => rw [branches]; exact .some .nil
  | cons ok _ _ inner tail =>
    rw [branches,branches]
    exact bindBoth (matched ok) fun _ _ eq =>
      bindBoth inner fun _ _ sub => bindBoth tail fun _ _ rest => .some (.cons eq sub rest)

theorem aligned (h : Aligned a b) : Option.Rel Equivalent (capture a) (capture b) := by
  unfold capture
  exact bindBoth (matched h.1) fun _ _ eq => bindBoth (paired h.2) fun _ _ seen => .some ⟨eq,seen⟩

theorem isolated (h : Aligned a b) (policy : Policy) :
    (capture a).bind (CodeC10ScrubTree.prepare policy) =
    (capture b).bind (CodeC10ScrubTree.prepare policy) := by
  have eq := aligned h
  generalize capture a = x, capture b = y at *
  cases eq with
  | none => rfl
  | some eq => exact CodeC10ScrubTree.isolated eq

def Stack (j : Job) (e : Seed) :=
  ∃ st, CodeC10TagBoundary.finish j.source = some st ∧
    CodeC10TagStage.Sound j.source.snapshot st ∧
    (∃ t, CodeC10ScrubState.clean st.vm = some t ∧
      CodeC10TagOrdinary.Clear (CodeC10TagOrdinary.tags t)) ∧
    ∀ i, 0x300000 ≤ i → ∀ z : Byte, z ≠ 0 →
      (e.mem i = z ↔ Visible j.source.snapshot st.writes i z)

inductive Stacks : List Call → List CodeC10ChildTree.Choice → Prop where
  | nil : Stacks [] []
  | cons {name j sub rest e inner tail} :
      Stack j e → Stacks sub inner → Stacks rest tail →
      Stacks (.child name j sub::rest) (.child name e inner::tail)

def Explained (a : Batch) (e : Seed) (cs : List CodeC10ChildTree.Choice) :=
  Stack a.root e ∧ Stacks a.calls cs

theorem stack {e : Seed} (seen : Recorded j r) (go : CodeC10ScrubTree.Launched policy r e) :
    Stack j e := by
  obtain ⟨st,run,eq,ok,_⟩ := seen.1
  have loaded := go.2.2
  rw [← eq] at loaded
  obtain ⟨t,cleaned,done,_⟩ := loaded.cleanup
  exact ⟨st,run,ok,⟨t,cleaned,CodeC10TagOrdinary.retired done⟩,
    fun _ lo _ nz => CodeC10ScrubReplay.stack ok loaded lo nz⟩

theorem stacks {cs : List CodeC10ChildTree.Choice} (seen : Traced xs bs)
    (go : CodeC10ScrubTree.Loaded policy bs cs) : Stacks xs cs := by
  induction seen generalizing cs with
  | nil =>
    cases go
    exact .nil
  | cons node _ _ inner tail =>
    cases go with
    | cons ready sub rest => exact .cons (stack node ready) (inner sub) (tail rest)

theorem explained {e : Seed} {cs : List CodeC10ChildTree.Choice} (seen : Captured a p)
    (go : CodeC10ScrubTree.Prepared policy p e cs) : Explained a e cs :=
  ⟨stack seen.1 go.1,stacks seen.2 go.2⟩

end SoraSwap.CodeC10TagTree

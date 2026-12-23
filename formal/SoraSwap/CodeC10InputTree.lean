/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputReplay

/-! Require raw transport evidence for every captured private VM, including
all descendants. A refused reconstruction at any depth stops publication. -/
namespace SoraSwap.CodeC10InputTree
open CodeC10InputReplay (Source prepare Recorded Similar)
open CodeC10ArgumentBrowser (Seed)
open CodeC10InputIsolation (both)
open CodeC10OwnerTree (Policy)
open CodeC10TagTree (Matched Paired Aligned)

structure Job where
  source : Source
  program : Seed
  finish : Bool

inductive Call where
  | child (name : String) (job : Job) (inside : List Call)

structure Batch where
  root : Job
  calls : List Call

def request (j : Job) : Option CodeC10TagTree.Job := do
  let past ← prepare j.source
  return ⟨past,j.program,j.finish⟩

def branches : List Call → Option (List CodeC10TagTree.Call)
  | [] => some []
  | .child name job sub::rest => do
    let r ← request job
    let xs ← branches sub
    let ys ← branches rest
    return .child name r xs::ys

def build (a : Batch) : Option CodeC10TagTree.Batch := do
  let j ← request a.root
  let xs ← branches a.calls
  return ⟨j,xs⟩

def Checked (j : Job) (r : CodeC10TagTree.Job) :=
  Recorded j.source r.source ∧ r.program = j.program ∧ r.finish = j.finish

inductive History : List Call → List CodeC10TagTree.Call → Prop where
  | nil : History [] []
  | cons {name j sub rest r xs ys} :
      Checked j r → History sub xs → History rest ys →
      History (.child name j sub::rest) (.child name r xs::ys)

def Verified (a : Batch) (b : CodeC10TagTree.Batch) := Checked a.root b.root ∧ History a.calls b.calls

def Related (j k : Job) :=
  Similar j.source k.source ∧ j.program = k.program ∧ j.finish = k.finish

inductive Parallel : List Call → List Call → Prop where
  | nil : Parallel [] []
  | cons {name j k l r xs ys} :
      Related j k → Parallel l r → Parallel xs ys →
      Parallel (.child name j l::xs) (.child name k r::ys)

def Same (a b : Batch) := Related a.root b.root ∧ Parallel a.calls b.calls

variable {j k : Job} {r : CodeC10TagTree.Job} {a b : Batch} {t : CodeC10TagTree.Batch}
    {xs ys : List Call} {bs : List CodeC10TagTree.Call}

theorem checked : request j = some r ↔ Checked j r := by
  cases r
  simp only [request,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    CodeC10TagTree.Job.mk.injEq,Checked,CodeC10InputReplay.recorded]
  constructor
  · rintro ⟨_,ok,rfl,rfl,rfl⟩
    exact ⟨ok,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨_,ok,rfl,rfl,rfl⟩

theorem traced : branches xs = some bs ↔ History xs bs := by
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
      exact .cons (checked.mp go) (inner inside) (tail last)
  · intro h
    induction h with
    | nil => rw [branches]
    | cons ok _ _ inner tail =>
      simp only [branches,checked.mpr ok,inner,tail,bind,pure,Option.bind_some]

theorem verified : build a = some t ↔ Verified a t := by
  cases t
  simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    CodeC10TagTree.Batch.mk.injEq,Verified,checked,traced]
  constructor
  · rintro ⟨_,ok,_,seen,rfl,rfl⟩
    exact ⟨ok,seen⟩
  · rintro ⟨ok,seen⟩
    exact ⟨_,ok,_,seen,rfl,rfl⟩

theorem related (h : Related j k) : Option.Rel Matched (request j) (request k) := by
  unfold request
  exact both (CodeC10InputReplay.together h.1) fun _ _ eq => .some ⟨eq,h.2.1,h.2.2⟩

theorem paired (h : Parallel xs ys) : Option.Rel Paired (branches xs) (branches ys) := by
  induction h with
  | nil => rw [branches]; exact .some .nil
  | cons ok _ _ inner tail =>
    rw [branches,branches]
    exact both (related ok) fun _ _ eq =>
      both inner fun _ _ sub => both tail fun _ _ rest => .some (.cons eq sub rest)

theorem aligned (h : Same a b) : Option.Rel Aligned (build a) (build b) := by
  unfold build
  exact both (related h.1) fun _ _ eq => both (paired h.2) fun _ _ seen => .some ⟨eq,seen⟩

theorem isolated (h : Same a b) (policy : Policy) :
    ((build a).bind CodeC10TagTree.capture).bind (CodeC10ScrubTree.prepare policy) =
    ((build b).bind CodeC10TagTree.capture).bind (CodeC10ScrubTree.prepare policy) := by
  have pair := aligned h
  generalize build a = l, build b = r at *
  cases pair with
  | none => rfl
  | some ok => exact CodeC10TagTree.isolated ok policy

end SoraSwap.CodeC10InputTree

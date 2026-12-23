/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubInstall

/-! A launch manifest includes a previous VM state and a program for
the browser request and each synchronous call. Preparation is local
to each VM. A refusal at any depth withholds the whole manifest. -/
namespace SoraSwap.CodeC10ScrubTree
open CodeC10ScrubState (Image)
open CodeC10ScrubInstall (Installed Fits load)
open CodeC10ScrubIsolation (Same)
open CodeC10ChildTree (Choice)
open CodeC10OwnerTree (Policy)
open CodeC10ArgumentBrowser (Seed)

structure Request where
  vm : Image
  program : Seed
  finish : Bool

inductive Branch where
  | child (address : String) (request : Request) (inside : List Branch)

structure Plan where
  root : Request
  branches : List Branch

def start (p : Policy) (r : Request) := load p r.vm r.program r.finish

def build (p : Policy) : List Branch → Option (List Choice)
  | [] => some []
  | .child name r sub::rest => do
    let seed ← start p r
    let inside ← build p sub
    let tail ← build p rest
    return .child name seed inside::tail

def prepare (p : Policy) (plan : Plan) : Option (Seed × List Choice) := do
  let seed ← start p plan.root
  let choices ← build p plan.branches
  return (seed,choices)

def Launched (p : Policy) (r : Request) (e : Seed) :=
  Fits p r.vm r.program ∧ r.finish ∧ Installed r.vm r.program e

inductive Loaded (p : Policy) : List Branch → List Choice → Prop where
  | nil : Loaded p [] []
  | cons {name r sub rest e inside tail} :
      Launched p r e → Loaded p sub inside → Loaded p rest tail →
      Loaded p (.child name r sub::rest) (.child name e inside::tail)

def Prepared (p : Policy) (plan : Plan) (e : Seed) (cs : List Choice) :=
  Launched p plan.root e ∧ Loaded p plan.branches cs

def Related (r s : Request) :=
  Same r.vm s.vm ∧ r.program = s.program ∧ r.finish = s.finish

inductive Parallel : List Branch → List Branch → Prop where
  | nil : Parallel [] []
  | cons {name r s left right xs ys} :
      Related r s → Parallel left right → Parallel xs ys →
      Parallel (.child name r left::xs) (.child name s right::ys)

def Equivalent (a b : Plan) := Related a.root b.root ∧ Parallel a.branches b.branches

variable {p : Policy} {r s : Request} {a b : Plan} {e : Seed}
  {xs ys : List Branch} {cs : List Choice}

theorem launched : start p r = some e ↔ Launched p r e := by
  constructor
  · intro pass
    have ok := CodeC10ScrubInstall.loaded.mp pass
    exact ⟨ok.1,ok.2.1,CodeC10ScrubInstall.installed pass⟩
  · rintro ⟨fit,finished,done⟩
    obtain ⟨t,go,_,same⟩ := done.cleanup
    exact CodeC10ScrubInstall.loaded.mpr ⟨fit,finished,t,go,same⟩

theorem loaded : build p xs = some cs ↔ Loaded p xs cs := by
  constructor
  · induction xs using build.induct generalizing cs with
    | case1 =>
      intro h
      rw [build] at h
      cases Option.some.inj h
      exact .nil
    | case2 name req sub rest inner tail =>
      simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
      rintro ⟨_,go,_,inside,_,last,rfl⟩
      exact .cons (launched.mp go) (inner inside) (tail last)
  · intro h
    induction h with
    | nil => rw [build]
    | cons ok _ _ inner tail =>
      simp only [build,launched.mpr ok,inner,tail,bind,pure,Option.bind_some]

theorem prepared : prepare p a = some (e,cs) ↔ Prepared p a e cs := by
  simp only [prepare,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prepared]
  constructor
  · rintro ⟨_,go,_,seen,rfl,rfl⟩
    exact ⟨launched.mp go,loaded.mp seen⟩
  · rintro ⟨go,seen⟩
    exact ⟨_,launched.mpr go,_,loaded.mpr seen,rfl,rfl⟩

theorem same (h : Related r s) : start p r = start p s := by
  rw [start,start,h.2.1,h.2.2,CodeC10ScrubInstall.isolated h.1]

theorem parallel (h : Parallel xs ys) : build p xs = build p ys := by
  induction h with
  | nil => rfl
  | cons eq _ _ sub rest => rw [build,build,same eq,sub,rest]

theorem isolated (h : Equivalent a b) : prepare p a = prepare p b := by
  rw [prepare,prepare,same h.1,parallel h.2]

end SoraSwap.CodeC10ScrubTree

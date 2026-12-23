/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Authority
import NativeC10Handlers

/-!
Model the ordinary deployed contract queue in the Initial executor.
The caller provides the live world projection at each handler boundary.
The projection receives the actual store produced by preceding handlers.
-/
namespace SoraSwap.NativeC10Live
open NativeC10Authority (Invocation Authorized rootValid valid)
open NativeC10Routing (Domains dispatch actor)
open NativeC10Handlers (Handled)
open NativeProgram (Call Store Step perform)
open NativeDirect (Row)
open NativeScale (Layout)
open CodeC10HostQueue (Effect)

abbrev Observe := Nat → Store → NativeC10Identity.World

abbrev Gate := Nat → NativeC10Identity.World → CodeC10HostQueue.Stamp → Bool

def Admitted (i : Invocation) (gate : Gate) (j : Nat) (w : NativeC10Identity.World)
    (s : CodeC10HostQueue.Stamp) := Authorized i w s ∧ gate j w s = true

variable {n : Nat}

def preflight (i : Invocation) (read : Observe) (w : Store) (es : List (Effect n)) :=
  rootValid i (read 0 w) && es.all fun e => valid i (read 0 w) e.origin

def check (i : Invocation) (read : Observe) (gate : Gate) (m : Layout n) (d : Domains) :
    Nat → Store → List (Effect n) → Bool
  | j,w,[] => rootValid i (read j w)
  | j,w,e :: es =>
    rootValid i (read j w) && (valid i (read j w) e.origin && gate j (read j w) e.origin) &&
      match dispatch m d e with
      | none => false
      | some c =>
        match perform w c with
        | .error _ => false
        | .ok u => rootValid i (read (j+1) u) && (valid i (read (j+1) u) e.origin &&
          gate j (read (j+1) u) e.origin) &&
          check i read gate m d (j+1) u es

def verify (i : Invocation) (read : Observe) (gate : Gate) (m : Layout n) (d : Domains)
    (w : Store) (es : List (Effect n)) :=
  preflight i read w es && check i read gate m d 0 w es

inductive Guarded (i : Invocation) (read : Observe) (gate : Gate) (m : Layout n) (d : Domains) :
    Nat → Store → List (Effect n) → List Call → List Row → Store → Prop where
  | done {j w} (root : rootValid i (read j w) = true) :
      Guarded i read gate m d j w [] [] [] w
  | cons {j w u v e es c cs row rs}
      (hit : dispatch m d e = some c) (step : Step w c row u)
      (before : Admitted i gate j (read j w) e.origin)
      (after : Admitted i gate j (read (j+1) u) e.origin)
      (tail : Guarded i read gate m d (j+1) u es cs rs v) :
      Guarded i read gate m d j w (e::es) (c::cs) (row::rs) v

variable {i : Invocation} {read : Observe} {gate : Gate} {m : Layout n} {d : Domains}
  {w v : Store} {es : List (Effect n)} {cs : List Call} {rs : List Row} {j : Nat}

theorem checks (h : Handled m d w es cs rs v) :
    check i read gate m d j w es = true ↔ Guarded i read gate m d j w es cs rs v := by
  induction h generalizing j with
  | done =>
    rw [check]
    exact ⟨fun h => .done h,fun h => by cases h; assumption⟩
  | cons hit _ step tail ih =>
    simp only [check,hit,step.ok,Bool.and_eq_true,NativeC10Authority.authorized,ih]
    constructor
    · rintro ⟨⟨_,before⟩,⟨_,after⟩,next⟩
      exact .cons hit step before after next
    · intro ok
      cases ok with
      | cons _ step' before after next =>
        have eq := step'.ok.symm.trans step.ok
        cases eq
        exact ⟨⟨before.1.root,before⟩,⟨after.1.root,after⟩,next⟩

structure Audited (i : Invocation) (read : Observe) (gate : Gate) (m : Layout n) (d : Domains)
    (w : Store) (es : List (Effect n)) (cs : List Call) (rs : List Row) (v : Store) : Prop where
  initial : rootValid i (read 0 w) = true
  queued : ∀ e ∈ es, Authorized i (read 0 w) e.origin
  each : Guarded i read gate m d 0 w es cs rs v

theorem verified (h : Handled m d w es cs rs v) :
    verify i read gate m d w es = true ↔ Audited i read gate m d w es cs rs v := by
  simp only [verify,preflight,Bool.and_eq_true,List.all_eq_true,NativeC10Authority.authorized,checks h]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun x => ⟨⟨x.initial,x.queued⟩,x.each⟩⟩

theorem Guarded.final (h : Guarded i read gate m d j w es cs rs v) :
    rootValid i (read (j + es.length) v) = true := by
  induction h with
  | done ok => exact ok
  | @cons j _ _ _ _ es _ _ _ _ _ _ _ _ _ ih =>
    rw [List.length_cons,show j + (es.length + 1) = j + 1 + es.length by omega]
    exact ih

theorem Guarded.position (h : Guarded i read gate m d j w es cs rs v)
    {left right : List (Effect n)} {e} (cut : es = left ++ e :: right) :
    ∃ x y c row front back early late,
      cs = front ++ c :: back ∧ rs = early ++ row :: late ∧
      front.length = left.length ∧ early.length = left.length ∧
      NativeProgram.run w front = .ok x ∧
      dispatch m d e = some c ∧ Step x c row y ∧
      Admitted i gate (j + left.length) (read (j + left.length) x) e.origin ∧
      Admitted i gate (j + left.length) (read (j + left.length + 1) y) e.origin ∧
      Guarded i read gate m d (j + left.length + 1) y right back late v := by
  subst es
  induction left generalizing w cs rs j with
  | nil =>
    cases h with
    | cons hit step before after tail =>
      exact ⟨_,_,_,_,[],_,[],_,rfl,rfl,rfl,rfl,rfl,hit,step,before,after,tail⟩
  | cons a left ih =>
    cases h with
    | @cons _ _ _ _ _ _ c _ r _ _ step _ _ tail =>
      obtain ⟨x,y,b,t,front,back,early,late,rfl,rfl,l1,l2,run,hit,one,before,after,next⟩ := ih tail
      rw [List.length_cons,show j + (left.length + 1) = j + 1 + left.length by omega]
      refine ⟨x,y,b,t,c :: front,back,r :: early,late,rfl,rfl,by simp [l1],by simp [l2],
        ?_,hit,one,before,after,next⟩
      simp [NativeProgram.run,step.ok,run]

end SoraSwap.NativeC10Live

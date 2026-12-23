/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestCalls
import SoraSwap.CodeC10DeliveryPacket

/-!
Internal service observations. Keep the states on both sides of each
host step, including services omitted by the principal-call projection.
The extra states are private inputs to local checks.
-/
namespace SoraSwap.CodeC10StateTrace
open CodeC10Guest (State Context run step setup initial execute current)
open CodeC10GuestHistory (Occurrence service entry)
open CodeC10GuestCalls (Invocation relevant)
open CodeC10ControlStep (fetchAt)
open CodeC10DeliveryPacket (state advance)

structure Edge where
  cut : Nat
  id : Nat
  before : State
  after : State

def visit (x : Edge) := entry x.cut x.before x.id

def push (id : Option Nat) (i : Nat) (s u : State) (xs : List Edge) :=
  match id with
  | none => xs
  | some tag => ⟨i,tag,s,u⟩ :: xs

def scan (c : Context) : Nat → Nat → State → Option (List Edge)
  | 0,_,_ => some []
  | n+1,i,s => do
    let u ← step c s
    let xs ← scan c n (i+1) u
    return push (service c s) i s u xs

def trace (j : Invocation) :=
  (setup j.ctx j.root j.regs).bind fun d =>
    scan j.ctx j.steps 0 (initial j.ctx j.root j.regs j.mem d)

variable {c : Context} {s : State} {n i : Nat} {xs : List Edge} {x : Edge} {j : Invocation}

theorem forget (c : Context) (n i : Nat) (s : State) :
    (scan c n i s).map (List.map visit) = CodeC10GuestHistory.scan c n i s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [scan,CodeC10GuestHistory.scan]
    cases hit : step c s with
    | none => rfl
    | some u =>
      simp only [bind,Option.bind_some]
      rw [← ih (i+1) u]
      cases scan c n (i+1) u <;> cases service c s <;> rfl

theorem history (j : Invocation) :
    (trace j).map (List.map visit) = j.history := by
  simp only [trace,Invocation.history,CodeC10GuestHistory.collect,Option.map_bind,Function.comp_def,forget]

theorem fromStart (ok : scan c n i s = some xs) (mem : x ∈ xs) :
    ∃ k < n, x.cut = i+k ∧ run c k s = some x.before ∧
      fetchAt c.image.file x.before.trail.frame.pc = some (.syscall x.id) ∧
      step c x.before = some x.after := by
  induction n generalizing i s xs with
  | zero => cases Option.some.inj ok; contradiction
  | succ n ih =>
    simp only [scan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hit,ys,tail,rfl⟩ := ok
    have next (h : x ∈ ys) : ∃ k < n+1, x.cut = i+k ∧ run c k s = some x.before ∧
        fetchAt c.image.file x.before.trail.frame.pc = some (.syscall x.id) ∧
        step c x.before = some x.after := by
      obtain ⟨k,lt,cut,ran,rest⟩ := ih tail h
      exact ⟨k+1,by omega,by omega,Option.bind_eq_some_iff.mpr ⟨u,hit,ran⟩,rest⟩
    cases h : service c s with
    | none => rw [h] at mem; exact next mem
    | some id =>
      rw [h,push,List.mem_cons] at mem
      rcases mem with rfl | later
      · exact ⟨0,Nat.succ_pos _,rfl,rfl,CodeC10GuestHistory.fetched.mp h,hit⟩
      · exact next later

structure Reached (j : Invocation) (x : Edge) : Prop where
  index : x.cut < j.steps
  before : state j x.cut = some x.before
  instruction : fetchAt j.image.file x.before.trail.frame.pc = some (.syscall x.id)
  action : step j.ctx x.before = some x.after
  after : state j (x.cut+1) = some x.after

theorem reached (ok : trace j = some xs) (mem : x ∈ xs) : Reached j x := by
  obtain ⟨d,start,scanned⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨k,lt,cut,ran,fetched,acted⟩ := fromStart scanned mem
  rw [Nat.zero_add] at cut
  refine ⟨by omega,?_,fetched,acted,?_⟩
  · exact Option.bind_eq_some_iff.mpr ⟨d,start,by rw [cut]; exact ran⟩
  · refine Option.bind_eq_some_iff.mpr ⟨d,start,?_⟩
    rw [cut,advance,ran]
    exact acted

theorem exactTrace (ok : trace j = some xs) :
    j.history = some (xs.map visit) ∧
    (∀ x ∈ xs, Reached j x) ∧
    xs.Pairwise (fun x y => x.cut < y.cut) ∧
    (∀ (k : Nat) (x : Edge), xs[k]? = some x → x.before.ordinal = k) ∧
    (j.done.isSome = true → j.calls = some ((xs.map visit).filter relevant)) := by
  have all : j.history = some (xs.map visit) := by rw [← history,ok]; rfl
  refine ⟨all,fun _ => reached ok,?_,?_,?_⟩
  · have p := CodeC10GuestHistory.ordered all
    rw [List.pairwise_map] at p
    exact p
  · intro k x hit
    exact CodeC10GuestHistory.ordinal all (j := k) (v := visit x) (by simp [hit])
  · intro done
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp done
    rw [Invocation.calls,h,all]
    rfl

end SoraSwap.CodeC10StateTrace

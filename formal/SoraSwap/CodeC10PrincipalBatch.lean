/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalTree

/-! Compute the concrete reader at each service cut. Require exactly
one heap cursor and privacy policy per write. The origin stays with
its original host instruction, even for repeated guest invocations. -/
namespace SoraSwap.CodeC10PrincipalBatch
open CodeC10PrincipalTree (Visit Live Pair collect)
open CodeC10PrincipalValue (Context)
open CodeC10PrincipalFrame (Frame settings inputs fields)
open CodeC10GuestQueue (Settings reads Aligned)
open CodeC10HostFrame (Request)
open CodeC10HostQueue (Origin Input)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10GuestIsolation (Same Children)
open CodeC10DeliveryPacket (state states)
open CodeC10Guest (State top)
open CodeC10Region (Region)

structure Policy where
  heap : Nat
  labels : List Region
  tags : List Nat

def frame (a : Visit) (m : Policy) (s : State) : Frame :=
  ⟨a.guest.image.file,m.heap,⟨top a.guest.ctx.gas,m.labels,m.tags⟩,s.space⟩

variable {n : Nat}

def atCut (c : Context n) (a : Visit) (m : Policy) (o : Origin) :=
  (state a.guest a.event.cut).map fun s => settings c (frame a m s) a.window o

def prepare (c : Context n) :
    List Visit → List Policy → List Origin → Option (List (Settings n))
  | [],[],[] => some []
  | a::us,m::ms,o::os => do
    let d ← atCut c a m o
    return d :: (← prepare c us ms os)
  | _,_,_ => none

def scan (c : Context n) (fuel : Nat) (j : Invocation) (xs : List Tree)
    (ms : List Policy) (items : List (Input n)) :=
  (collect fuel j xs).bind fun us => prepare c us ms (items.map Input.origin)

inductive Checked (c : Context n) :
    List Visit → List Policy → List Origin → List (Settings n) → List (Request n) → Prop where
  | nil : Checked c [] [] [] [] []
  | cons {a m o us ms os ds r rs} (s : State) :
      Live a → state a.guest a.event.cut = some s →
      inputs (frame a m s) a.window → fields c (frame a m s) a.window r →
      Checked c us ms os ds rs →
      Checked c (a::us) (m::ms) (o::os) (settings c (frame a m s) a.window o::ds) (r::rs)

variable {c : Context n} {us vs : List Visit} {ms : List Policy} {os : List Origin}
    {ds : List (Settings n)} {rs : List (Request n)} {a b : Visit} {m : Policy} {o : Origin}
    {fuel : Nat} {j k : Invocation} {xs ys : List Tree} {items : List (Input n)}

theorem checked (all : ∀ a ∈ us, Live a) (got : prepare c us ms os = some ds)
    (seen : reads (us.map Visit.window) ds = some rs) : Checked c us ms os ds rs := by
  induction us generalizing ms os ds rs with
  | nil =>
    cases ms <;> cases os <;> try contradiction
    cases Option.some.inj got
    cases Option.some.inj seen
    exact .nil
  | cons a us tail =>
    cases ms <;> cases os <;> try contradiction
    simp only [prepare,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at got
    obtain ⟨d,pos,more,next,rfl⟩ := got
    obtain ⟨s,ran,rfl⟩ := Option.map_eq_some_iff.mp pos
    simp only [List.map_cons,reads,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
    obtain ⟨r,head,rest,after,rfl⟩ := seen
    obtain ⟨safe,values⟩ := CodeC10PrincipalFrame.accepted
      (c := c) (a := frame a _ s) (w := a.window) head
    exact .cons s (all _ List.mem_cons_self) ran safe values
      (tail (fun _ h => all _ (List.mem_cons_of_mem _ h)) next after)

theorem lengths (ok : Checked c us ms os ds rs) :
    us.length = ms.length ∧ ms.length = rs.length ∧ ds.map Settings.origin = os := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ _ _ _ _ _ ih => simp [settings,ih.1,ih.2.1,ih.2.2]

theorem equal (eq : Pair a b) : atCut c a m o = atCut c b m o := by
  rcases a with ⟨j,v⟩
  rcases b with ⟨k,w⟩
  change Same j k ∧ v = w at eq
  obtain ⟨same,rfl⟩ := eq
  unfold atCut
  change (state j v.cut).map _ = (state k v.cut).map _
  have eqState (s t : State) (h : CodeC10GuestPrivacy.Same s t) :
      settings c (frame ⟨j,v⟩ m s) (Visit.window ⟨j,v⟩) o =
      settings c (frame ⟨k,v⟩ m t) (Visit.window ⟨k,v⟩) o := by
    cases same
    unfold settings
    rw [CodeC10PrincipalFrame.stale (u := t.space) h.space]
    rfl
  cases hj : state j v.cut with
  | none =>
    cases hk : state k v.cut with
    | none => rfl
    | some t =>
      obtain ⟨_,hit,_⟩ := states same.symm _ _ hk
      rw [hj] at hit
      contradiction
  | some s =>
    obtain ⟨t,hk,rel⟩ := states same _ _ hj
    rw [hk]
    exact congrArg some (eqState _ _ rel)

theorem paired (eq : Aligned Pair us vs) :
    prepare c us ms os = prepare c vs ms os := by
  induction eq generalizing ms os with
  | nil => rfl
  | cons pair _ tail =>
    cases ms <;> cases os <;> simp only [prepare]
    rw [equal pair,tail]

theorem isolated (same : Same j k) (rest : Children xs ys) :
    scan c fuel j xs ms items = scan c fuel k ys ms items := by
  unfold scan
  have bindEq {α β : Type} (x : Option α) (f : α → Option β) :
      x.bind f = (x.map f).join := by cases x <;> rfl
  rw [bindEq,bindEq]
  exact congrArg Option.join (CodeC10GuestPrivacy.project
    (CodeC10PrincipalTree.paired same rest) (CodeC10PrincipalTree.paired same.symm rest.symm)
    (fun _ _ h => paired h))

end SoraSwap.CodeC10PrincipalBatch

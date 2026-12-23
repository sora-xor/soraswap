/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalFrame
import SoraSwap.CodeC10DeliveryPacket

/-! Recover the issuing invocation for every principal write, preserving
order and repetitions. The caller resumes after its child's last entry. -/
namespace SoraSwap.CodeC10PrincipalTree
open CodeC10GuestCalls (Invocation Site place)
open CodeC10GuestHistory (Occurrence entry)
open CodeC10GuestTree (Tree Principal Closed Weave distinct descend)
open CodeC10GuestIsolation (Same Children outputs)
open CodeC10ControlStep (fetchAt)
open CodeC10DeliveryPacket (state)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10GuestQueue (Window)
open CodeC10Guest (current)
open AssetAccess (Entry)

structure Visit where
  guest : Invocation
  event : Occurrence

def Visit.site (a : Visit) := place a.guest a.event
def Visit.window (a : Visit) := a.site.window

def walk : Nat → Invocation → List Occurrence → List Tree → Option (List Visit)
  | _,_,[],[] => some []
  | _,_,[],_::_ => none
  | 0,_,_::_,_ => none
  | fuel+1,j,v::vs,children => do
    if v.id = 0xa9 then
      let .node k sub :: rest := children | none
      let ys ← k.calls
      let body ← walk fuel k ys sub
      return body ++ (← walk fuel j vs rest)
    else return ⟨j,v⟩ :: (← walk fuel j vs children)

def collect (fuel : Nat) (j : Invocation) (ts : List Tree) :=
  j.calls.bind fun vs => walk fuel j vs ts

def Live (a : Visit) :=
  let j := a.guest
  let v := a.event
  v.cut < j.steps ∧ ∃ s, state j v.cut = some s ∧
    fetchAt j.image.file s.trail.frame.pc = some (.syscall v.id) ∧
    v.regs = current s ∧ v.ordinal = s.ordinal ∧ v.trail = s.trail

variable {j k : Invocation} {files : List Loaded} {bundle : List Entry} {table : Table}
    {vs : List Occurrence} {xs ys : List Tree} {ps : List Principal} {fuel : Nat}
    {us vs' : List Visit}

theorem localLive (ok : j.calls = some vs) : ∀ v ∈ vs, Live ⟨j,v⟩ := by
  intro v mem
  obtain ⟨_,i,lt,u,key,ran,hit,rfl⟩ := (CodeC10GuestCalls.enumerates ok).mp mem
  exact ⟨lt,u,ran,hit,rfl,rfl,rfl⟩

theorem aligned (joined : Weave files bundle table j vs xs ps)
    (live : ∀ v ∈ vs, Live ⟨j,v⟩) (ok : walk fuel j vs xs = some us) :
    us.map Visit.site = ps.map Principal.site ∧ ∀ a ∈ us, Live a := by
  induction joined generalizing fuel us with
  | nil =>
    cases Option.some.inj (show some [] = some us by simpa [walk] using ok)
    simp
  | write op id _ tail =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      simp only [walk,id,distinct op,↓reduceIte,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨more,ran,rfl⟩ := ok
      obtain ⟨eq,all⟩ := tail (fun v mem => live v (List.mem_cons_of_mem _ mem)) ran
      exact ⟨by rw [List.map_cons,List.map_cons,eq]; rfl,
        fun a h => (List.mem_cons.mp h).elim
          (fun ha => ha.symm ▸ live _ List.mem_cons_self) (all a)⟩
  | call id _ _ called _ _ inside tail =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      simp only [walk,id,↓reduceIte,called,bind,pure,Option.bind_some,Option.bind_eq_some_iff,
        Option.some.injEq] at ok
      obtain ⟨left,ran,right,next,rfl⟩ := ok
      obtain ⟨eq,all⟩ := inside (localLive called) ran
      obtain ⟨other,rest⟩ := tail (fun v mem => live v (List.mem_cons_of_mem _ mem)) next
      refine ⟨?_,fun a h => (List.mem_append.mp h).elim (all a) (rest a)⟩
      rw [List.map_append,List.map_append,eq,other,List.map_map]
      rfl

theorem ordered (closed : Closed files bundle table j xs ps)
    (ok : collect fuel j xs = some us) :
    us.map Visit.window = CodeC10GuestJournal.windows ps ∧ ∀ a ∈ us, Live a := by
  obtain ⟨_,vs,called,joined⟩ := closed
  rw [collect,called,Option.bind_some] at ok
  obtain ⟨order,all⟩ := aligned joined (localLive called) ok
  have eq := congrArg (List.map Site.window) order
  rw [List.map_map,List.map_map] at eq
  exact ⟨eq,all⟩

open CodeC10GuestQueue (Aligned)
open CodeC10MemoryPort (Mirrors)

def Pair (a b : Visit) := Same a.guest b.guest ∧ a.event = b.event

theorem append {l₁ l₂ r₁ r₂ : List Visit} (left : Aligned Pair l₁ l₂) (right : Aligned Pair r₁ r₂) :
    Aligned Pair (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction left with
  | nil => exact right
  | cons eq _ ih => exact .cons eq ih

theorem parallel (same : Same j k) (rest : Children xs ys) :
    Mirrors (Aligned Pair) (walk fuel j vs xs) (walk fuel k vs ys) := by
  intro us ran
  induction fuel generalizing j k xs ys vs us with
  | zero =>
    cases rest <;> cases vs <;> try contradiction
    cases Option.some.inj ran
    exact ⟨[],rfl,.nil⟩
  | succ n ih =>
    cases vs with
    | nil =>
      cases rest <;> try contradiction
      cases Option.some.inj ran
      exact ⟨[],rfl,.nil⟩
    | cons v vs =>
      by_cases call : v.id = 0xa9
      · cases rest with
        | nil => simp [walk,call] at ran
        | cons child sub tail =>
          simp only [walk,call,↓reduceIte,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
          obtain ⟨cs,done,body,inside,after,steps,rfl⟩ := ran
          obtain ⟨childList,h,rel⟩ := ih child sub _ inside
          obtain ⟨tailList,g,eq⟩ := ih same tail _ steps
          refine ⟨_,?_,append rel eq⟩
          simp [walk,call,← (outputs child).2,done,h,g]
      · simp only [walk,call,↓reduceIte,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
        obtain ⟨tail,done,rfl⟩ := ran
        obtain ⟨more,h,eq⟩ := ih same rest _ done
        exact ⟨⟨k,v⟩::more,by simp [walk,call,h],.cons ⟨same,rfl⟩ eq⟩

theorem paired (same : Same j k) (rest : Children xs ys) :
    Mirrors (Aligned Pair) (collect fuel j xs) (collect fuel k ys) := by
  intro us ran
  obtain ⟨vs,found,pass⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ws,ok,eq⟩ := parallel same rest us pass
  exact ⟨ws,Option.bind_eq_some_iff.mpr ⟨vs,(outputs same).2.symm.trans found,ok⟩,eq⟩

end SoraSwap.CodeC10PrincipalTree

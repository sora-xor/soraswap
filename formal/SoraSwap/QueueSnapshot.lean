/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueClock
import SoraSwap.QueueLifecycle

/-! A view reads the tip, World and membership at separate instants.
Only a successful generation comparison can supply an admission view.
World can include any other inputs to the projected fee decision. -/
namespace SoraSwap.QueueSnapshot

open QueueClock (Clock Path valid stable)
open QueueStore (Store Quote)
open QueueLifecycle (Action Result)

variable {α : Type}

structure View (α : Type) where
  height : Nat
  world : α
  committed : Nat → Bool

abbrev Cut (α : Type) := Clock (View α)

def Ready (x : Cut α) := valid x.generation ∧ x.generation % 2 = 0

def sample (tip world members : Cut α) : View α :=
  ⟨tip.value.height,world.value.world,members.value.committed⟩

structure Read (start tip world members last : Cut α) : Prop where
  stamp : valid start.generation
  hashes : Path start tip
  accounts : Path tip world
  inputs : Path world members
  done : Path members last

def acquire (start tip world members last : Cut α) : Option (Cut α) :=
  if stable start.generation last.generation then
    some ⟨last.generation,sample tip world members⟩
  else none

def Captured (last view : Cut α) :=
  ∃ start tip world members, Read start tip world members last ∧
    acquire start tip world members last = some view

def next (x : Cut α) (v : View α) : Cut α := ⟨x.generation + 2,v⟩

structure Job (α : Type) where
  id : Nat
  price : View α → Quote

structure Point (α : Type) where
  cut : Cut α
  fees : Store

inductive Event (α : Type) where
  | silent
  | refresh (v : View α)
  | enqueue (x : Job α) (view : Cut α) (fifo : Bool)
  | release (i : Nat)
  | publish (v : View α) (ids : List Nat)

def action : Event α → Action
  | .enqueue x view fifo => .enqueue x.id (x.price view.value) fifo
  | .release i => .retire [i]
  | .publish _ ids => .retire ids
  | _ => .skip

def update (x : Cut α) : Event α → Cut α
  | .publish v _ | .refresh v => next x v
  | _ => x

def serial (p : Point α) (e : Event α) : Point α × Result :=
  let r := QueueLifecycle.step p.fees (action e)
  (⟨update p.cut e,r.1⟩,r.2)

variable {x y z u v r : Cut α}

theorem coherent (read : Read x y z u v) (ok : acquire x y z u v = some r) :
    x = v ∧ y = v ∧ z = v ∧ u = v ∧ r = v ∧ Ready v := by
  unfold acquire at ok
  split at ok
  · rename_i seen
    have all := QueueClock.append read.hashes (QueueClock.append read.accounts
      (QueueClock.append read.inputs read.done))
    have a := QueueClock.unchanged all read.stamp seen
    have b := (QueueClock.between read.hashes
      (QueueClock.append read.accounts (QueueClock.append read.inputs read.done)) read.stamp seen).2
    have c := (QueueClock.between (QueueClock.append read.hashes read.accounts)
      (QueueClock.append read.inputs read.done) read.stamp seen).2
    have d := (QueueClock.between (QueueClock.append read.hashes
      (QueueClock.append read.accounts read.inputs)) read.done read.stamp seen).2
    rw [b,c,d] at ok
    exact ⟨a,b,c,d,(Option.some.inj ok).symm,
      (QueueClock.monotone all read.stamp).1,(QueueClock.accepted.mp seen).2⟩
  · contradiction

theorem captured (ok : Captured v r) : r = v ∧ Ready v := by
  obtain ⟨_,_,_,_,read,h⟩ := ok
  exact (coherent read h).2.2.2.2

theorem immediate (ok : Ready x) : Captured x x := by
  refine ⟨x,x,x,x,⟨ok.1,.refl _,.refl _,.refl _,.refl _⟩,?_⟩
  rw [acquire,ite_eq_left (QueueClock.accepted.mpr ⟨rfl,ok.2⟩)]
  rfl

theorem ready_next (ok : Ready x) (limit : x.generation + 2 < QueueClock.modulus)
    (w : View α) : Ready (next x w) := by
  have even := ok.2
  simp only [Ready,valid,next]
  omega

theorem changed (ok : Ready x) (limit : x.generation + 2 < QueueClock.modulus)
    (w : View α) : Path x (next x w) := by
  obtain ⟨g,a⟩ := x
  have even : g % 2 = 0 := ok.2
  have odd : (g+1) % 2 = 1 := by omega
  exact .cons (.start (QueueClock.enter.mpr ⟨even,limit,rfl⟩))
    (.cons (.install odd) (.cons (.close odd) (.refl _)))

end SoraSwap.QueueSnapshot

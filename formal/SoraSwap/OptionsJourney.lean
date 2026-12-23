/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsFinish
import SoraSwap.OptionsPeak

/-!
An ordered options history across oracle publications. Each segment
continues with the actual book, counters, clock and balances of its
predecessor. The same source policy applies to all user attempts.
-/
namespace SoraSwap.OptionsJourney
open SignerTimeline (Population)
open MultiSigner (Call ledger)
open NoticeTrace (Entry steps consistent)
open OptionsStream (Frame)
open OptionsPosted (Manager)
open PostedHistory (Policy)
open OptionsFinish (Final)

inductive Event (pop : Population) (n m p : Nat) where
  | item (event : OptionsStream.Event pop n p)
  | publish (a : Final m)

variable {n m p : Nat} {pop : Population} {sc : Ledger.Asset → Nat} {d : Policy n}
  {s u v z : Frame n m p} {e : Event pop n m p} {xs l r : List (Event pop n m p)}
  {prior : Ledger.State n} {a : Final m} {x : Call n}

def trace (xs : List (Event pop n m p)) := xs.filterMap fun
  | .item (.user entry) => some entry
  | _ => none

def advance (sc : Ledger.Asset → Nat) (d : Policy n) (u : Frame n m p) :
    Event pop n m p → Option (Frame n m p)
  | .item event => OptionsStream.advance sc d u event
  | .publish a => OptionsFinish.update u a

def run (sc : Ledger.Asset → Nat) (d : Policy n) (s : Frame n m p) :
    List (Event pop n m p) → Option (Frame n m p)
  | [] => some s
  | e :: rest => (advance sc d s e).bind fun w => run sc d w rest

theorem append (sc : Ledger.Asset → Nat) (d : Policy n) (s : Frame n m p)
    (l r : List (Event pop n m p)) :
    run sc d s (l ++ r) = (run sc d s l).bind fun w => run sc d w r := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    simp only [List.cons_append,run,Option.bind_assoc,ih]

theorem cut (ok : run sc d s xs = some z) (loc : xs = l ++ r) :
    ∃ u, run sc d s l = some u ∧ run sc d u r = some z := by
  rw [loc,append] at ok
  exact Option.bind_eq_some_iff.mp ok

theorem occurrence (ok : run sc d s xs = some z) (loc : xs = l ++ e :: r) :
    ∃ u v, run sc d s l = some u ∧ advance sc d u e = some v ∧ run sc d v r = some z := by
  obtain ⟨u,first,rest⟩ := cut ok loc
  obtain ⟨v,one,tail⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨u,v,first,one,tail⟩

theorem stream (sc : Ledger.Asset → Nat) (d : Policy n) (s : Frame n m p)
    (ys : List (OptionsStream.Event pop n p)) :
    run sc d s (ys.map (Event.item (m := m))) = OptionsStream.run sc d s ys ∧
    trace (ys.map (Event.item (m := m))) = OptionsStream.trace ys := by
  induction ys generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons event rest ih =>
    constructor
    · simp only [List.map_cons,run,advance,OptionsStream.run,(ih _).1]
    · cases event <;> simp only [List.map_cons,trace,OptionsStream.trace,List.filterMap_cons] <;>
        first | exact (ih s).2 | exact congrArg (List.cons _) (ih s).2

theorem splice {c : OptionsCustody.Projection.Config n}
    {f g h : OptionsCustody.Projection.Factory n m p} {before after : Nat}
    (left : OptionsCustody.History c f g before) (right : OptionsCustody.History c g h after) :
    OptionsCustody.History c f h (before + after) := by
  induction right with
  | start => exact left
  | rejected _ auth who i deny ih => exact .rejected ih auth who i deny
  | accepted _ auth who i ok ih =>
    rw [← Nat.add_assoc]
    exact .accepted ih auth who i ok

/-- Oracle events can change the final result. They cannot move cash,
    consume an ID, or change the manager's identity and permissions. -/
structure At (sc : Ledger.Asset → Nat) (s z : Frame n m p) (prior : Ledger.State n) : Prop where
  fixed : z.manager = {s.manager with opening := z.manager.opening, feed := z.manager.feed}
  current : OptionsStream.At sc z z prior
  custody : ∃ swept, OptionsCustody.History s.manager.config s.book.cash z.book.cash swept
  clock : s.book.slot ≤ z.book.slot
  next : s.book.next ≤ z.book.next

theorem At.config (h : At sc s z prior) : z.manager.config = s.manager.config := by
  rw [h.fixed]

theorem At.start (h : OptionsStream.At sc s s prior) : At sc s s prior := by
  exact ⟨rfl,h,⟨0,.start⟩,Nat.le_refl _,Nat.le_refl _⟩

theorem At.thenStep {balance : Ledger.State n} (h : At sc s u prior)
    (next : At sc u v balance) : At sc s v balance := by
  obtain ⟨x,left⟩ := h.custody
  obtain ⟨y,right⟩ := next.custody
  rw [h.config] at right
  refine ⟨?_,next.current,⟨_,splice left right⟩,Nat.le_trans h.clock next.clock,
    Nat.le_trans h.next next.next⟩
  have fixed := next.fixed
  rw [h.fixed] at fixed
  exact fixed

theorem At.interval (h : OptionsStream.At sc u v prior) : At sc u v prior := by
  have cfg : v.manager.config = u.manager.config := by rw [h.fixed]
  refine ⟨h.fixed,⟨rfl,h.scale,h.product.restart⟩,?_,h.product.history.clock,h.product.history.next⟩
  rw [← cfg]; exact h.product.history.custody

theorem At.finish (h : OptionsStream.At sc u u prior) (ok : OptionsFinish.update u a = some v) :
    At sc u v prior := by
  obtain ⟨clock,slot,fixed,cash,next⟩ := OptionsFinish.updated ok
  have opening : v.manager.opening = a.now := by rw [fixed]
  have config : v.manager.config = u.manager.config := by rw [fixed]
  have scale : v.manager.scale = u.manager.scale := by rw [fixed]
  refine ⟨by rw [opening]; exact fixed,OptionsStream.initial ?_ (by rw [opening,slot]; exact Nat.le_refl _) ?_ ?_,
    ⟨0,by rw [cash]; exact .start⟩,by rw [slot]; exact clock,Nat.le_of_eq next.symm⟩
  · rw [config,cash,next]; exact h.product.safe
  · rw [OptionsPosted.State.ledger,cash]; exact h.product.balances
  · rw [config,scale]; exact h.scale

theorem one (h : OptionsStream.At sc u u prior) (status : consistent prior (trace [e]) = true)
    (ok : advance sc d u e = some v) : At sc u v (ledger prior (steps (trace [e]))) := by
  cases e with
  | publish a => exact At.finish h ok
  | item i =>
    have user : trace ([.item i] : List (Event pop n m p)) = OptionsStream.trace [i] := by
      cases i <;> rfl
    rw [user] at status ⊢
    exact At.interval (OptionsStream.kept h status (Option.bind_eq_some_iff.mpr ⟨_,ok,rfl⟩))

theorem kept (h : OptionsStream.At sc s s prior) (status : consistent prior (trace xs) = true)
    (ok : run sc d s xs = some z) : At sc s z (ledger prior (steps (trace xs))) := by
  induction xs generalizing s prior with
  | nil => cases ok; exact At.start h
  | cons e xs ih =>
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    have split : trace (e :: xs) = trace [e] ++ trace xs := by
      change trace ([e] ++ xs) = _
      exact List.filterMap_append
    rw [split,NoticeTrace.append,Bool.and_eq_true] at status
    have current := one h status.1 first
    rw [split,show steps (trace [e] ++ trace xs) = steps (trace [e]) ++ steps (trace xs)
      from List.map_append,SharedSeries.ledger_append]
    exact current.thenStep (ih current.current status.2 rest)

theorem accounting (h : OptionsStream.At sc s s prior)
    (status : consistent prior (trace xs) = true) (ok : run sc d s xs = some z) :
    z.book.ledger.supply = s.book.ledger.supply ∧
    OptionsCustody.Terminal s.book.cash.book z.book.cash.book ∧
    ∃ swept, OptionsCustody.History s.manager.config s.book.cash z.book.cash swept ∧
      OptionsCustody.excess s.manager.config z.book.cash + swept =
        OptionsCustody.excess s.manager.config s.book.cash := by
  obtain ⟨swept,calls⟩ := (kept h status ok).custody
  obtain ⟨_,supply,terminal,excess⟩ := OptionsCustody.accounting h.product.ready.1 calls
  exact ⟨supply,terminal,swept,calls,excess⟩

end SoraSwap.OptionsJourney

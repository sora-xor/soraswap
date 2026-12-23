/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsJourney

/-!
Follow an open position across other calls, marks and series-wide
settlement. Reconstruct its oracle history from the supplied events.
The result list proves that two finals cannot affect one open position.
-/
namespace SoraSwap.OptionsLineage
open OptionsJourney (Event trace run advance At)
open OptionsStream (Frame)
open OptionsPosted (Manager Feed)
open OptionsPeak (log)
open OptionsExercise (Log)
open OptionsExercise.Projection (Packet Context)
open OptionsCustody.Projection (Ticket)
open OptionsLifecycle (Closed)
open NoticeTrace (consistent steps)
open SignerTimeline (Population)
open PostedHistory (Policy)

variable {n m p : Nat} {pop : Population} {d : Policy n} {sc : Ledger.Asset → Nat}
  {s u v z : Frame n m p} {e : Event pop n m p} {xs l r : List (Event pop n m p)}
  {prior : Ledger.State n} {k : Fin p} {j : Fin m} {pos : Ticket n m}

def packet (mgr : Manager n m p) (k : Fin p) (j : Fin m) :
    Event pop n m p → Option (Context n × Packet)
  | .item (.mark a) => if k = a.key then some (OptionsMark.context mgr a,a.packet) else none
  | .publish a => if j = a.series then some (OptionsFinish.context mgr a,a.packet) else none
  | .item (.user _) => none

def final (j : Fin m) : Event pop n m p → Option Packet
  | .publish a => if j = a.series then some a.packet else none
  | _ => none

def history (s : Frame n m p) (k : Fin p) (j : Fin m) (xs : List (Event pop n m p)) :=
  (xs.filterMap (packet s.manager k j)).reverse ++ log s.manager k

structure Preserved (s z : Frame n m p) (k : Fin p) (pos : Ticket n m)
    (xs : List (Event pop n m p)) : Prop where
  position : z.book.cash.book.positions k = some pos
  writer : (z.book.cash.book.seats pos.series).writer = (s.book.cash.book.seats pos.series).writer
  terms : (z.book.rounds pos.series).terms = (s.book.rounds pos.series).terms
  previous : (z.book.rounds pos.series).previous = (s.book.rounds pos.series).previous
  entries : log z.manager k = history s k pos.series xs
  results : (z.book.rounds pos.series).result.toList =
    xs.filterMap (final pos.series) ++ (s.book.rounds pos.series).result.toList

theorem unchanged {i : OptionsStream.Event pop n p}
    (ok : OptionsStream.advance sc d u i = some v) :
    log v.manager k = history u k j [.item i] := by
  cases i with
  | user entry =>
    have same : v.manager = u.manager := by
      cases entry with
      | observe => cases ok; rfl
      | invoke _ done =>
        cases done
        · cases ok; rfl
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
          rfl
    rw [same]; rfl
  | mark a =>
    obtain ⟨mgr,updated,rfl⟩ := Option.map_eq_some_iff.mp ok
    change log mgr k = _
    rw [OptionsPeak.change updated]
    by_cases hit : k = a.key <;> simp [history,packet,hit]

theorem step (h : OptionsStream.At sc u u prior) (status : consistent prior (trace [e]) = true)
    (ok : advance sc d u e = some v) (seen : u.book.cash.book.positions k = some pos)
    (live : pos.closed = false) :
    Preserved u v k pos [e] ∨ Closed v.book.cash k := by
  cases e with
  | item i =>
    have projected : trace ([.item i] : List (Event pop n m p)) = OptionsStream.trace [i] := by
      cases i <;> rfl
    rw [projected] at status
    have next : OptionsStream.run sc d u [i] = some v :=
      Option.bind_eq_some_iff.mpr ⟨v,ok,rfl⟩
    have good := OptionsStream.kept h status next
    rcases good.product.history.fixed k pos seen live with ⟨kept,same,writer⟩ | done
    · obtain ⟨terms,rest⟩ := Prod.mk.inj same
      obtain ⟨previous,remaining⟩ := Prod.mk.inj rest
      have result := (Prod.mk.inj remaining).2
      refine .inl ⟨kept,writer,terms,previous,unchanged ok,?_⟩
      change (_ : Option Packet).toList = (_ : Option Packet).toList
      exact congrArg Option.toList result
    · exact .inr done
  | publish a =>
    have pass : OptionsFinish.update u a = some v := ok
    obtain ⟨_,_,_,cash,_⟩ := OptionsFinish.updated pass
    obtain ⟨terms,previous⟩ := OptionsFinish.fixed pass pos.series
    refine .inl ⟨by rw [cash]; exact seen,by rw [cash],terms,previous,?_,?_⟩
    · by_cases same : pos.series = a.series
      · obtain ⟨f,feed,_,_,record,_⟩ := OptionsFinish.installed pass seen live same
        simp [log,history,packet,same,feed,record]
      · have outside : OptionsFinish.live u a k = false := by
          simp [OptionsFinish.live,seen,same]
        simp [log,history,packet,same,OptionsFinish.unchanged pass outside]
    · by_cases same : pos.series = a.series
      · obtain ⟨allowed,_,_,result⟩ := OptionsFinish.finished pass
        simp [final,same,result,allowed.pending]
      · simp [final,same,OptionsFinish.other pass same]

theorem combine (h : At sc s u prior)
    (first : Preserved s u k pos l) (second : Preserved u z k pos r) :
    Preserved s z k pos (l ++ r) := by
  refine ⟨second.position,second.writer.trans first.writer,second.terms.trans first.terms,
    second.previous.trans first.previous,?_,?_⟩
  · have same : packet (pop := pop) u.manager k pos.series = packet s.manager k pos.series := by
      rw [h.fixed]; rfl
    rw [second.entries,history,same,first.entries,history,history,List.filterMap_append,
      List.reverse_append,List.append_assoc]
  · rw [second.results,first.results,List.filterMap_append]
    cases left : l.filterMap (final pos.series) with
    | nil => simp
    | cons head rest =>
      cases right : r.filterMap (final pos.series) with
      | nil => simp
      | cons other tail =>
        have two := congrArg List.length second.results
        rw [first.results] at two
        simp [left,right] at two
        cases eq : (z.book.rounds pos.series).result <;> simp [eq] at two

theorem tracked (h : OptionsStream.At sc s s prior) (status : consistent prior (trace xs) = true)
    (ok : run sc d s xs = some z) (seen : s.book.cash.book.positions k = some pos)
    (live : pos.closed = false) :
    Preserved s z k pos xs ∨ Closed z.book.cash k := by
  induction xs generalizing s prior with
  | nil => cases ok; exact .inl ⟨seen,rfl,rfl,rfl,rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    have split : trace (e :: xs) = trace [e] ++ trace xs := by
      change trace ([e] ++ xs) = _
      exact List.filterMap_append
    rw [split,NoticeTrace.append,Bool.and_eq_true] at status
    have current := OptionsJourney.one h status.1 one
    rcases step h status.1 one seen live with start | ⟨done,here,closed⟩
    · rcases ih current.current status.2 rest start.position with kept | terminal
      · exact .inl (combine current start kept)
      · exact .inr terminal
    · have terminal := (OptionsJourney.accounting current.current status.2 rest).2.1
      exact .inr ⟨done,terminal k done here closed,closed⟩

theorem open_end {other : Ticket n m}
    (h : OptionsStream.At sc s s prior) (status : consistent prior (trace xs) = true)
    (ok : run sc d s xs = some z) (seen : s.book.cash.book.positions k = some pos)
    (live : pos.closed = false) (found : z.book.cash.book.positions k = some other)
    (active : other.closed = false) :
    other = pos ∧ Preserved s z k pos xs := by
  rcases tracked h status ok seen live with kept | ⟨done,here,closed⟩
  · exact ⟨Option.some.inj (found.symm.trans kept.position),kept⟩
  · cases Option.some.inj (here.symm.trans found)
    exact False.elim (Bool.false_ne_true (active.symm.trans closed))

theorem Preserved.unique (h : Preserved s z k pos xs) :
    (xs.filterMap (final pos.series)).length +
      (s.book.rounds pos.series).result.toList.length ≤ 1 := by
  rw [← List.length_append,← h.results]
  cases (z.book.rounds pos.series).result <;> simp

theorem Preserved.once {a : OptionsFinish.Final m} (h : Preserved s z k pos xs)
    (loc : xs = l ++ .publish a :: r) (same : pos.series = a.series) :
    (s.book.rounds pos.series).result = none ∧ (z.book.rounds pos.series).result = some a.packet ∧
    l.filterMap (final pos.series) = [] ∧ r.filterMap (final pos.series) = [] := by
  have bound := h.unique
  have result := h.results
  rw [loc,List.filterMap_append,List.filterMap_cons,final,ite_eq_left same] at bound result
  simp only [List.length_append,List.length_cons] at bound
  have left : l.filterMap (final pos.series) = [] := List.eq_nil_of_length_eq_zero (by omega)
  have right : r.filterMap (final pos.series) = [] := List.eq_nil_of_length_eq_zero (by omega)
  have initial : (s.book.rounds pos.series).result = none := by
    cases opened : (s.book.rounds pos.series).result with
    | none => rfl
    | some msg => simp [opened] at bound
  refine ⟨initial,?_,left,right⟩
  cases last : (z.book.rounds pos.series).result <;>
    simp [left,right,initial,last] at result ⊢
  exact result

theorem Preserved.no_second {a b : OptionsFinish.Final m} {middle : List (Event pop n m p)}
    (h : Preserved s z k pos xs) (loc : xs = l ++ .publish a :: (middle ++ .publish b :: r))
    (first : pos.series = a.series) (second : pos.series = b.series) : False := by
  have empty := (h.once loc first).2.2.2
  simp [final,second] at empty

theorem Preserved.mark {a : OptionsMark.Mark p} (h : Preserved s z k pos xs)
    (seen : Event.item (.mark a) ∈ xs) (same : k = a.key) :
    a.level.toNat ≤ OptionsExercise.highest (log z.manager k) := by
  rw [h.entries]
  apply OptionsPeak.dominates (mgr := s.manager) (a := a)
  exact List.mem_append_left _ (List.mem_reverse.mpr
    (List.mem_filterMap.mpr ⟨_,seen,by simp [packet,same]⟩))

end SoraSwap.OptionsLineage

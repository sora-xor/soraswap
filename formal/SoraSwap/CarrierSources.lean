/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CarrierHistory
import SoraSwap.TransactionPosition

namespace SoraSwap.CarrierSources
open SigningFiles (Bytes)
open CallPayload (transactionId)
open WireList (Capture)

inductive Outcome where
  | rejected
  | idle
  | paid
  deriving DecidableEq

structure Ticket where
  raw : Bytes
  result : Outcome
  deriving DecidableEq

/-- Other ordinary inputs still occupy their exact block slots. -/
inductive Source where
  | outside (id : Bytes)
  | tracked (ticket : Ticket)

def identify : Source → Bytes
  | .outside id => id
  | .tracked t => transactionId t.raw

def select : Source → Option Ticket
  | .outside _ => none
  | .tracked t => some t

def paid (t : Ticket) := if t.result = .paid then some t.raw else none
def ids (chain : List Source) := chain.map identify
def tickets (chain : List Source) := chain.filterMap select
def payments (chain : List Source) := (tickets chain).filterMap paid
def payload (cap : Capture) := cap.frame.payload

variable {chain : List Source} {ts : List Ticket} {t : Ticket} {v : Capture}
  {k i j : Nat} {a b : Source} {raw : Bytes}

theorem outcomeIndependent (left right : List Source) (raw : Bytes) (x y : Outcome) :
    ids (left ++ .tracked ⟨raw,x⟩ :: right) = ids (left ++ .tracked ⟨raw,y⟩ :: right) := by
  simp [ids,identify]

theorem splitAt {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (hit : (xs.filterMap f)[k]? = some y) :
    ∃ l x r, xs = l ++ x :: r ∧ f x = some y ∧ (l.filterMap f).length = k := by
  induction xs generalizing k with
  | nil => simp at hit
  | cons x xs ih =>
    cases eq : f x with
    | none =>
      simp [eq] at hit
      obtain ⟨l,z,r,rfl,ok,pos⟩ := ih hit
      exact ⟨x :: l,z,r,rfl,ok,by simp [eq,pos]⟩
    | some b =>
      cases k with
      | zero =>
        simp [eq] at hit
        exact ⟨[],x,xs,rfl,by rw [eq,hit],rfl⟩
      | succ k =>
        simp [eq] at hit
        obtain ⟨l,z,r,rfl,ok,pos⟩ := ih hit
        exact ⟨x :: l,z,r,rfl,ok,by simp [eq,pos]⟩

theorem slot (hit : (tickets chain)[k]? = some t) :
    ∃ l r, chain = l ++ .tracked t :: r ∧ (tickets l).length = k := by
  obtain ⟨l,x,r,eq,yes,pos⟩ := splitAt (f := select) hit
  cases x with
  | outside => contradiction
  | tracked w => cases Option.some.inj yes; exact ⟨l,r,eq,pos⟩

theorem payment (hit : (payments chain)[k]? = some raw) :
    ∃ l r, chain = l ++ .tracked ⟨raw,.paid⟩ :: r ∧ (payments l).length = k := by
  unfold payments tickets at hit
  rw [List.filterMap_filterMap] at hit
  obtain ⟨l,x,r,eq,yes,pos⟩ := splitAt hit
  refine ⟨l,r,?_,by rwa [payments,tickets,List.filterMap_filterMap]⟩
  cases x with
  | outside => contradiction
  | tracked w =>
    rcases w with ⟨b,o⟩
    cases o <;> simp [select,paid] at yes
    subst b
    exact eq

theorem bound (hit : a ∈ chain) : identify a ∈ ids chain := by
  exact List.mem_map.mpr ⟨a,hit,rfl⟩

theorem unique (distinct : (ids chain).Nodup) (one : chain[i]? = some a)
    (two : chain[j]? = some b) (same : identify a = identify b) : i = j := by
  have left : (ids chain)[i]? = some (identify a) := by rw [ids,List.getElem?_map,one]; rfl
  have right : (ids chain)[j]? = some (identify b) := by rw [ids,List.getElem?_map,two]; rfl
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left).choose distinct).mp
    (left.trans ((congrArg some same).trans right.symm))

end SoraSwap.CarrierSources

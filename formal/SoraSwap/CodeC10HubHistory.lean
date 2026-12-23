/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubTransition

/-! Consecutive accepted n3x receipts share the actual intermediate
store and ledger. The next request may have a different user, access
policy, approval or set of private proof bytes. -/
namespace SoraSwap.CodeC10HubHistory
open CodeC10HubTransition (Opened Trusted Evidence roots verify opened settled)
open CodeC10HubBook (Access Data parse)
open CodeC10HubBacking (paid)
open CodeC10HubQuote (Quote Posted closing)
open StatePoint (Store)
open StateCell (Codec)
open AssetIntent (Ticket)
open Ledger (State Op Admit Backed)
open N3xExecution (collected)
open N3xExecution.Projection (reserves)
open AssetInstruction (Resolution)
open MultiSigner (Directory)

structure Line (n : Nat) where
  ticket : Ticket
  access : Access n
  resolve : Resolution n
  users : Directory
  auth : Admit n
  evidence : Evidence
  ops : List (Op n)
  quantity : Nat

variable {n : Nat} {c : Codec} {a : String} {b d e : Store} {l m z : State n}
  {u v : Line n} {x y : Quote n}

structure Entry (c : Codec) (a : String) (u : Line n) (b e : Store)
    (l z : State n) (x : Quote n) : Prop where
  address : u.ticket.address = a
  state : Opened c b e u.evidence u.access u.resolve u.users u.ticket u.auth l u.ops u.quantity x
  ledger : Ledger.run u.auth l u.ops = some z

theorem entry (safe : Trusted b e u.evidence) (name : u.ticket.address = a)
    (ok : verify c (roots b e) u.evidence u.access u.resolve u.users u.ticket
      u.auth l u.ops u.quantity = some x)
    (ran : Ledger.run u.auth l u.ops = some z) :
    Entry c a u b e l z x :=
  ⟨name,opened safe ok,ran⟩

theorem Entry.posted (h : Entry c a u b e l z x) : Posted x l z (closing x) :=
  settled h.state h.ledger

theorem linked (first : Entry c a u b d l m x) (second : Entry c a v d e m z y) :
    y.previous = ⟨x.previous.names,x.previous.terms,x.plan.book⟩ ∧
    y.venue.state = x.plan.book := by
  have left := first.state.final.decoded
  rw [first.address,← second.address] at left
  have same := Option.some.inj (left.symm.trans second.state.initial.decoded)
  have next := first.posted.next
  rw [same,second.state.quote.opening] at next
  have eq := Option.some.inj next
  exact ⟨eq,second.state.quote.configured.current.trans (congrArg Data.book eq)⟩

theorem cannotClaimTwice (first : Entry c a u b d l m x)
    (second : Entry c a v d e m z y) (claim : x.request = .claim) :
    y.request ≠ .claim := by
  intro again
  have paying {w : Line n} {db db' : Store} {s s' : State n} {p : Quote n}
      (line : Entry c a w db db' s s' p) (name : p.request = .claim) :
      0 < reserves p.venue.state ∧ reserves p.plan.book = 0 := by
    have parsed := line.state.quote.priced.fields
    rw [name] at parsed
    have out := line.posted.settled.outcome
    cases h : p.input <;> rw [h] at parsed out <;> try contradiction
    exact ⟨out.2.2.2.2.1,out.2.2.2.2.2.1⟩
  have pos := (paying second again).1
  rw [(linked first second).2,(paying first claim).2] at pos
  exact Nat.lt_irrefl 0 pos

/-- The two book endpoints are indices derived from actual openings. -/
inductive History (c : Codec) (a : String) :
    Store → Store → State n → State n → Data → Data → List (Line n) → Nat → Prop
  | first {u : Line n} {b d : Store} {l m : State n} {x : Quote n}
      (h : Entry c a u b d l m x) :
      History c a b d l m x.previous ⟨x.previous.names,x.previous.terms,x.plan.book⟩
        [u] (collected x.input x.plan)
  | more {v : Line n} {b d e : Store} {l m z : State n} {y : Quote n}
      {start prior : Data} {us : List (Line n)} {total : Nat}
      (old : History c a b d l m start prior us total) (next : Entry c a v d e m z y)
      (continuity : prior = y.previous) :
      History c a b e l z start ⟨y.previous.names,y.previous.terms,y.plan.book⟩
        (us ++ [v]) (total + collected y.input y.plan)

theorem lastEntry {start prior : Data} {us : List (Line n)} {total : Nat}
    (h : History c a b d l m start prior us total) :
    ∃ prev db item quote, Entry c a item db d prev m quote ∧
      prior = ⟨quote.previous.names,quote.previous.terms,quote.plan.book⟩ := by
  cases h with
  | first h => exact ⟨_,_,_,_,h,rfl⟩
  | more _ next _ => exact ⟨_,_,_,_,next,rfl⟩

theorem append {start prior : Data} {us : List (Line n)} {total : Nat}
    (old : History c a b d l m start prior us total) (next : Entry c a v d e m z y) :
    History c a b e l z start ⟨y.previous.names,y.previous.terms,y.plan.book⟩
      (us ++ [v]) (total + collected y.input y.plan) := by
  obtain ⟨_,_,_,_,last,rfl⟩ := lastEntry old
  exact .more old next (linked last next).1.symm

theorem accounting {start finish : Data} {us : List (Line n)} {total : Nat}
    (h : History c a b e l z start finish us total) :
    start.names = finish.names ∧ start.terms = finish.terms ∧
    paid start.book + total = paid finish.book ∧
    paid start.book + total + reserves finish.book =
      finish.book.mintFees + finish.book.redeemFees ∧
    (Backed l → Backed z) := by
  induction h with
  | first h =>
    have change := h.posted.fees.symm
    have final := h.posted.maintained.fees
    rw [h.state.quote.configured.current] at change final
    exact ⟨rfl,rfl,change,final,h.posted.backed⟩
  | more old next prev ih =>
    obtain ⟨names,rates,before,_,back⟩ := ih
    rw [prev,← next.state.quote.configured.current] at before
    have hn := congrArg Data.names prev
    have hr := congrArg Data.terms prev
    refine ⟨names.trans hn,rates.trans hr,?_,?_,
      fun h => next.posted.backed (back h)⟩
    · rw [← Nat.add_assoc,before]; exact next.posted.fees.symm
    · rw [← Nat.add_assoc,before]; exact next.posted.maintained.fees

end SoraSwap.CodeC10HubHistory

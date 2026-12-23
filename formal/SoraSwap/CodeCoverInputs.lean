/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverDecode
import SoraSwap.CoverScan

/-! Branch replies for an initialized, accurately read manager. Amounts
and prices are in 10⁻²⁸ units. The two balance calls during a sale see
one snapshot. Arithmetic below assumes representable host operations. -/
namespace SoraSwap.CodeCoverInputs
open CodeCoverQuestions (Answers Question)
open CoverExecution
open CoverExecution.Projection (cash lookup)
open CoverScan (Table)
variable {n : Nat}

structure Definition where
  found : Bool
  scale : Option Nat

def tick (g : Definition) := 10 ^ (28 - g.scale.getD 28)

structure Accurate (g : Definition) (c : Config n) : Prop where
  found : g.found = true
  range : g.scale.getD 28 ≤ 28
  aligned : tick g = c.tick

def constant : Answers
  | .fixed => true
  | _ => false

def self (src dst : Fin n) : Answers
  | .self => decide (dst = src)
  | q => constant q

def owner (c : Config n) (actor : Fin n) : Answers
  | .owner => decide (actor = c.owner)
  | q => constant q

def present (s : State n) (id : Nat) : Answers
  | .stored => (lookup s id).isSome
  | q => constant q

def amount (q : Nat) : Answers
  | .positive => decide (q > 0)
  | other => constant other

def withdraw (c : Config n) (s : State n) (q : Nat) : Answers
  | .surplus => decide (cash c s ≥ s.reserved + q)
  | other => amount q other

def sale (g : Definition) (c : Config n) (k : Controls n) (s : State n) (a : Terms) : Answers
  | .selling => !k.withdrawalOnly
  | .running => !k.safeMode
  | .backlog => decide (k.backlog ≤ k.cap)
  | .configured => k.configured
  | .fresh => decide (k.stale ≥ 1)
  | .lower => decide (a.lower ≥ 0)
  | .bounds => decide (a.upper > a.lower)
  | .width => decide ((a.upper - a.lower) * 10000 ≥ a.upper * k.width)
  | .payout => decide (a.payout ≥ k.minPayout)
  | .found => g.found
  | .explicit => g.scale.isSome
  | .precision => decide (a.payout / tick g * tick g = a.payout)
  | .notional => decide (a.notional > 0)
  | .minTerm => decide (a.term ≥ k.minTerm)
  | .maxTerm => decide (a.term ≤ k.maxTerm)
  | .duration => decide (a.duration ≥ k.minDuration)
  | .inTerm => decide (a.duration ≤ a.term)
  | .required => decide (a.required ≥ k.minCount)
  | .cap => decide (a.required ≤ 64)
  | .premium => decide (a.premium * 10000 ≥ a.payout * k.rate)
  | .space => decide (s.live < 64)
  | .backed => decide (cash c s ≥ s.reserved)
  | .possible => decide (cash c s + a.premium ≥ s.reserved + a.payout)
  | q => constant q

def payout (x : Ticket n) : Answers
  | .claimable => decide (x.status = 2)
  | .unpaid => decide (x.paid = 0)
  | .positivePayout => decide (x.terms.payout > 0)
  | q => constant q

def claim (c : Config n) (s : State n) (actor : Fin n) (now : Nat) (x : Ticket n) : Answers
  | .policyOwner => decide (actor = x.owner)
  | .funded => decide (cash c s ≥ x.terms.payout)
  | .elapsed => decide (now ≥ x.ready + 7200)
  | q => payout x q

def closure (s : State n) (b : Table) (id : Nat) (x : Ticket n) : Answers
  | .covered => decide (s.reserved ≥ x.terms.payout)
  | .positiveIndex => decide (b.index id ≥ 1)
  | .inRange => decide (b.index id ≤ b.count)
  | .matches => decide (b.slot (b.index id) = id)
  | .shift => decide (b.index id ≠ b.count)
  | q => constant q

end SoraSwap.CodeCoverInputs

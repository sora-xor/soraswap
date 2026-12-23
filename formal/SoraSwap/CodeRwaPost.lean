/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaDecode
import SoraSwap.CodeRwaTrace

/-! Decode the packets, return cells and post-state of each successful
method. Show that the abort paths do not propose any effects. -/
namespace SoraSwap.CodeRwaPost
open CodeRwaDecode (Proposal stage frame packets writes)
open CodeRwaMachine (Path)
open CodeRwaSpec (spec)
open CodeRwaSelect (Encoding Accurate floorQuote unit exact_quote)
open Redemption (Config State Ticket Action)
open Redemption.Projection (put quote)

variable {n m : Nat}

def openTicket (c : Config n) (s : State n m) (a : Fin n) (slot : Nat) (i : Fin m)
    (q payment period : Nat) : Proposal n m :=
  ⟨[⟨c.share,.transfer a c.custody q⟩],
   {s with reserved := s.reserved + q,
           ticket := put s i ⟨a,q,s.price,payment,slot+period,1⟩},none⟩

def redeem (c : Config n) (s : State n m) (a : Fin n) (i : Fin m) (r : Ticket n) :
    Proposal n m :=
  ⟨[⟨c.nav,.transfer a r.owner r.payout⟩,⟨c.share,.transfer c.custody a r.shares⟩],
   {s with total := s.total - r.shares, reserved := s.reserved - r.shares,
           ticket := put s i {r with status := 2}},some r.payout⟩

def refund (c : Config n) (s : State n m) (i : Fin m) (r : Ticket n) : Proposal n m :=
  ⟨[⟨c.share,.transfer c.custody r.owner r.shares⟩],
   {s with reserved := s.reserved - r.shares, ticket := put s i {r with status := 3}},none⟩

variable (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat) (i : Fin m)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem reported (p t h : Nat) :
    stage z c s a slot (.report p t h) (spec (.report .ok)) =
      some ⟨[],{s with price := p, total := t, status := h},none⟩ :=
  rfl

theorem configured (k : Nat) :
    stage z c s a slot (.window k) (spec (.window .ok)) =
      some ⟨[],{s with window := k},none⟩ :=
  rfl

theorem requested (q : Nat) (layout : Accurate z c s) :
    stage z c s a slot (.request i q 0) (spec (.request (.ok z.scale.isSome z.window.isSome))) =
      some (openTicket c s a slot i q (quote c q s.price) s.window) := by
  rw [← exact_quote layout,← layout.2]
  cases z with
  | mk scale window => cases scale <;> cases window <;> rfl

theorem settled {r : Ticket n} (found : s.ticket i = some r) :
    stage z c s a slot (.settle i) (spec (.settle .ok)) =
      some (redeem c s a i r) := by
  simp only [stage,frame,found]
  rfl

theorem cancelled {r : Ticket n} (found : s.ticket i = some r) :
    stage z c s a slot (.cancel i) (spec (.cancel .ok)) =
      some (refund c s i r) := by
  simp only [stage,frame,found]
  rfl

def noEffects (p : Path) : Bool :=
  match (spec p).final with
  | .returned _ => true
  | .aborted _ _ => (packets (spec p).log).isEmpty && (writes (spec p).log).isEmpty

theorem clean : CodeRwaSpec.paths.all noEffects = true := by decide +kernel

theorem abort (p : Path) (op : Action m) {table code : Nat}
    (fail : (spec p).final = .aborted table code) :
    stage z c s a slot op (spec p) = none ∧
      packets (spec p).log = [] ∧ writes (spec p).log = [] := by
  have check := List.all_eq_true.mp clean p (CodeRwaSpec.exhaustive p)
  simp [noEffects,fail] at check
  exact ⟨by simp [stage,fail],check⟩

end SoraSwap.CodeRwaPost

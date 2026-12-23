/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeClaims

/-! Review an ordered permit list against actual reported releases and
local calls. The schedule must be issued independently. Both identifiers
are checked even when a later schedule binds a different route or name. -/
namespace SoraSwap.BridgeRetirement
open BridgeClaims (Payout units)
open Settlement (Call Controls Registry State)
variable {n : Nat}

structure Permit (n : Nat) where
  payout : Payout
  message : Nat
  route : Nat
  key : Nat
  vault : Fin n
  authority : Fin n

structure Item (n : Nat) where
  paid : Payout
  call : Call n
  controls : Controls n
  auth : Ledger.Admit n

structure Book (n : Nat) where
  cash : State n
  burns : List Nat

abbrev Execute (n : Nat) :=
  Controls n → Ledger.Admit n → State n → Call n → Option (State n)

def directed (p : Permit n) (x : Item n) :=
  match x.call.direction with
  | .receive caller recipient => caller == p.authority && recipient == p.vault
  | .send .. => false

def assigned (c : Registry n) (xor : Ledger.Asset) (p : Permit n) (x : Item n) :=
  decide (p.payout = x.paid ∧ 0 < x.paid.gross ∧ p.message = x.call.id ∧
    p.route = x.call.route ∧ p.key = c.key x.call.route ∧ c.asset p.key = xor ∧
    c.homeDomain p.key = 0 ∧ p.vault = c.vault p.key ∧
    x.call.amount = units x.paid) && directed p x

def step (execute : Execute n) (c : Registry n) (xor : Ledger.Asset)
    (s : Book n) (p : Permit n) (x : Item n) : Option (Book n) := do
  if assigned c xor p x && decide (x.paid.burn ∉ s.burns) then
    let t ← execute x.controls x.auth s.cash x.call
    if BridgeReconciliation.check c s.cash t x.call (units x.paid)
        (Settlement.operation c x.call) then
      some ⟨t,x.paid.burn :: s.burns⟩
    else none
  else none

def run (execute : Execute n) (c : Registry n) (xor : Ledger.Asset) :
    Book n → List (Permit n) → List (Item n) → Option (Book n)
  | s, [], [] => some s
  | s, p :: ps, x :: xs => (step execute c xor s p x).bind fun t => run execute c xor t ps xs
  | _, _, _ => none

def review (execute : Execute n) (c : Registry n) (xor : Ledger.Asset)
    (s : Book n) (ps : List (Permit n)) (xs : List (Item n)) :=
  match run execute c xor s ps xs with
  | none => (s,false)
  | some t => (t,true)

variable {execute : Execute n} {c : Registry n} {xor : Ledger.Asset} {s t u : Book n}
  {p : Permit n} {x : Item n} {ps qs : List (Permit n)} {xs ys : List (Item n)}

theorem directed_iff : directed p x = true ↔
    x.call.direction = .receive p.authority p.vault := by
  cases h : x.call.direction <;> simp [directed,h]

theorem assigned_iff : assigned c xor p x = true ↔
    p.payout = x.paid ∧ 0 < x.paid.gross ∧ p.message = x.call.id ∧
    p.route = x.call.route ∧ p.key = c.key x.call.route ∧ c.asset p.key = xor ∧
    c.homeDomain p.key = 0 ∧ p.vault = c.vault p.key ∧
    x.call.amount = units x.paid ∧ x.call.direction = .receive p.authority p.vault := by
  simp only [assigned,Bool.and_eq_true,decide_eq_true_eq,directed_iff,and_assoc]

theorem accepted : step execute c xor s p x = some t ↔
    assigned c xor p x = true ∧ x.paid.burn ∉ s.burns ∧
    execute x.controls x.auth s.cash x.call = some t.cash ∧
    BridgeReconciliation.check c s.cash t.cash x.call (units x.paid)
      (Settlement.operation c x.call) = true ∧ t.burns = x.paid.burn :: s.burns := by
  cases t with
  | mk cash burns =>
    unfold step
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split
    · rename_i ok
      cases h : execute x.controls x.auth s.cash x.call with
      | none => simp
      | some v =>
        simp only [bind,Option.bind]
        split <;> simp_all <;> grind
    · simp_all

structure Retired (c : Registry n) (xor : Ledger.Asset) (s t : Book n)
    (p : Permit n) (x : Item n) : Prop where
  matched : assigned c xor p x = true
  posted : Settlement.settle c x.controls x.auth s.cash x.call = some t.cash
  authorized : p.authority = x.controls.proofAuthority
  noPacket : Settlement.operation c x.call = none
  balances : t.cash.ledger = s.cash.ledger
  outgoing : t.cash.outbound = s.cash.outbound ∧ t.cash.nextNonce = s.cash.nextNonce
  debit : ∀ k, t.cash.locked k + (if k = p.key then units p.payout else 0) = s.cash.locked k
  burnFresh : p.payout.burn ∉ s.burns
  messageFresh : s.cash.consumed p.message = false
  burns : t.burns = p.payout.burn :: s.burns
  used : ∀ i, t.cash.consumed i = true ↔ i = p.message ∨ s.cash.consumed i = true

theorem retired (ok : step (Settlement.settle c) c xor s p x = some t) :
    Retired c xor s t p x := by
  obtain ⟨matched,fresh,post,test,burns⟩ := accepted.mp ok
  obtain ⟨same,_,id,_,key,_,home,vault,amount,direction⟩ := assigned_iff.mp matched
  rw [key] at home vault
  have auth := Settlement.incoming_guard post direction
  have idle := (BridgeReconciliation.retired post direction home test).1
  have record : t.cash = Settlement.record c s.cash x.call t.cash.ledger := by
    unfold Settlement.settle at post
    split at post
    · obtain ⟨l,_,eq⟩ := Option.map_eq_some_iff.mp post
      rw [← eq]
      simp [Settlement.record,direction]
    contradiction
  refine ⟨matched,post,auth.1,?_,idle,?_,?_,by rwa [same],by rw [id]; exact auth.2.1,
    by rwa [same],?_⟩
  · simp [Settlement.operation,direction,home,vault]
  · rw [record]
    simp [Settlement.record,direction]
  · intro k
    have change := Settlement.locked_delta post k
    by_cases eq : k = p.key
    · rw [key] at eq
      simpa [Settlement.localFlow,Settlement.Call.outgoing,same,amount,key,direction,home,eq]
        using change
    · rw [key] at eq
      simpa [Settlement.localFlow,key,eq] using change
  · intro i
    rw [record]
    by_cases eq : i = x.call.id <;> simp [Settlement.record,direction,id,eq]

theorem cons : run execute c xor s (p :: ps) (x :: xs) = some u ↔
    ∃ t, step execute c xor s p x = some t ∧ run execute c xor t ps xs = some u := by
  rw [run,Option.bind_eq_some_iff]

theorem refused : review execute c xor s ps xs = (t,false) ↔
    t = s ∧ run execute c xor s ps xs = none := by
  unfold review
  cases run execute c xor s ps xs <;> simp [eq_comm]

theorem reviewed : review execute c xor s ps xs = (t,true) ↔
    run execute c xor s ps xs = some t := by
  unfold review
  cases run execute c xor s ps xs <;> simp

end SoraSwap.BridgeRetirement

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowPosted
import SoraSwap.BodyBook

/-!
Outside custody only the two opening routes and fill_intent can spend
funds. For a fill the body names an intent and an output quantity. The
asset and maker come from the immutable offer. Without that offer the
signed amount is a conservative limit for each possible output asset.
-/
namespace SoraSwap.EscrowTerms

open Ledger (Asset)
open Escrow (Row)
open EscrowExecution (Call)
open EscrowPosted (Manager Route State)
open PostedHistory (Policy)
open BodyBook (Body)
open AssetIntent (Ticket)

variable {n : Nat} {c : Manager n} {d : Policy n} {r : Route} {i : Call n}
  {id : Nat} {b : Body} {actor : Fin n} {t : Ticket}

inductive Charge where
  | fund (coin : Asset) (q : Nat)
  | deliver (id q : Nat)
  | free
  deriving DecidableEq

def charge (id : Nat) : Call n → Charge
  | .openEscrow _ coin q .. | .openIntent coin _ q .. => .fund coin q
  | .fill q => .deliver id q
  | _ => .free

def parse (d : Policy n) (c : Manager n) (f : WriterBody.Input) : Route → Option Charge
  | .openEscrow => do
    let coin ← (f.args.lookup "asset").bind d.resolve.asset
    return .fund coin (← (f.args.lookup "amount").bind AssetNumber.quantity)
  | .openIntent => do
    let coin ← (f.args.lookup "input_asset").bind d.resolve.asset
    return .fund coin (← (f.args.lookup "amount_in").bind AssetNumber.quantity)
  | .fill => do
    let id ← (f.args.lookup "intent_id").bind c.identify
    return .deliver id (← (f.args.lookup "amount_out").bind AssetNumber.quantity)
  | _ => some .free

def decode (d : Policy n) (c : Manager n) (b : Body) : Option (Fin n × Charge) := do
  let f ← WriterBody.decode d.users b.1 b.2
  let r ← EscrowPosted.route f.signature.root
  if f.address = c.address ∧ r.venue = c.venue then
    return (← d.resolve.account (d.users b.1).account,← parse d c f r)
  else none

theorem priced (args : EscrowPosted.read c d.resolve t r = some (id,i)) :
    parse d c (WriterBody.input t) r = some (charge id i) := by
  cases r <;>
    simp only [EscrowPosted.read,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,Prod.mk.injEq] at args
  · obtain ⟨_,_,_,_,_,rfl⟩ := args
    rfl
  · obtain ⟨_,_,_,rfl⟩ := args
    rfl
  · obtain ⟨_,_,_,_,_,rfl⟩ := args
    rfl
  · obtain ⟨_,_,_,_,asset,h,q,hq,_,_,_,_,_,rfl⟩ := args
    change ((EscrowPosted.asset d.resolve t "asset").bind fun a =>
      (EscrowPosted.quantity t "amount").bind fun x => some (Charge.fund a x)) = _
    rw [h,Option.bind_some,hq]
    rfl
  · obtain ⟨_,_,_,rfl⟩ := args
    rfl
  · obtain ⟨_,_,_,rfl⟩ := args
    rfl
  · obtain ⟨_,name,_,qty,rfl,rfl⟩ := args
    change ((EscrowPosted.identify c t "intent_id").bind fun name =>
      (EscrowPosted.quantity t "amount_out").bind fun x => some (Charge.deliver name x)) = _
    rw [name,Option.bind_some,qty]
    rfl
  · obtain ⟨_,_,asset,h,_,_,q,hq,_,_,_,_,_,_,_,_,_,rfl⟩ := args
    change ((EscrowPosted.asset d.resolve t "input_asset").bind fun a =>
      (EscrowPosted.quantity t "amount_in").bind fun x => some (Charge.fund a x)) = _
    rw [h,Option.bind_some,hq]
    rfl

theorem decoded (body : WriterBody.decode d.users b.1 b.2 = some (WriterBody.input t))
    (name : t.signature.root = r.name) (who : d.resolve.account (d.users b.1).account = some actor)
    (address : t.address = c.address) (venue : r.venue = c.venue)
    (args : EscrowPosted.read c d.resolve t r = some (id,i)) :
    decode d c b = some (actor,charge id i) := by
  have addr : (WriterBody.input t).address = c.address := address
  have entry : (WriterBody.input t).signature.root = r.name := name
  simp only [decode,body,entry,EscrowPosted.named,ite_eq_left (And.intro addr venue),who,
    priced (d := d) args,Option.bind_eq_bind,Option.bind_some]
  rfl

def offer (z : State n) (id : Nat) := (z.book.book id).map Row.terms

def ceiling (coin : Asset) : Charge → Nat
  | .fund a q => if a = coin then q else 0
  | .deliver _ q => q
  | .free => 0

def outgoing (z : State n) (w : Fin n) (coin : Asset) : Charge → Nat
  | .fund a q => if a = coin then q else 0
  | .deliver id q =>
    match offer z id with
    | some ⟨owner,_,_,_,.intent output ..⟩ =>
      if output = coin then if w = owner then 0 else q else 0
    | _ => 0
  | .free => 0

def price (d : Policy n) (c : Manager n) (w : Fin n) (f : Charge → Nat) (b : Body) :=
  match decode d c b with
  | some (actor,cost) => if w = actor then f cost else 0
  | none => 0

def limit (d : Policy n) (c : Manager n) (w : Fin n) (coin : Asset) :=
  price d c w (ceiling coin)

def cap (d : Policy n) (c : Manager n) (z : State n) (w : Fin n) (coin : Asset) :=
  price d c w (outgoing z w coin)

theorem bounded (d : Policy n) (c : Manager n) (z : State n) (w : Fin n) (coin : Asset) (b : Body) :
    cap d c z w coin b ≤ limit d c w coin b := by
  simp only [limit,cap,price]
  split
  · rename_i actor cost _
    split
    · cases cost with
      | fund | free => exact Nat.le_refl _
      | deliver =>
        simp only [outgoing,ceiling]
        split <;> grind
    exact Nat.le_refl _
  exact Nat.le_refl _

end SoraSwap.EscrowTerms

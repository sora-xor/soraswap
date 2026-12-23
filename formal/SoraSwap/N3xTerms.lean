/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyBook
import SoraSwap.N3xContinuity

/-!
External wallet amounts for one n3x hub. The debit is computed from
the body, directory and fixed deployment, without observing an approval,
the reserve book or any transfer. Redemption and fee payouts also need
the book at the start of the call. A fee recipient need not be the signer.
-/
namespace SoraSwap.N3xTerms

open N3xExecution.Projection (Input minted amounts)
open N3xContinuity (Hub Cursor)
open N3xIntent (Route)
open PostedHistory (Policy)
open Ledger (Asset)
open N3xLedger (totalAt)
open BodyBook (Body)
open AssetIntent (Ticket)

variable {n : Nat} {d : Policy n} {h : Hub n} {i : Input n} {r : Route} {t : Ticket}
  {b : Body} {actor : Fin n}

def parse (d : Policy n) (f : WriterBody.Input) : Route → Option (Input n)
  | .deposit => do
    let x ← (f.args.lookup "usdt_in").bind AssetNumber.quantity
    let y ← (f.args.lookup "usdc_in").bind AssetNumber.quantity
    let z ← (f.args.lookup "kusd_in").bind AssetNumber.quantity
    return .deposit x y z
  | .burn => do
    return .burn (← (f.args.lookup "n3x_amount").bind AssetNumber.quantity)
  | .claim => do
    return .claimFees (← d.resolve.account (← f.args.lookup "recipient"))

def decode (d : Policy n) (h : Hub n) (b : Body) : Option (Fin n × Input n) := do
  let f ← WriterBody.decode d.users b.1 b.2
  if f.address = h.address then
    let actor ← d.resolve.account (d.users b.1).account
    let r ← N3xIntent.route f.signature.root
    return (actor,← parse d f r)
  else none

theorem read (d : Policy n) (t : Ticket) (r : Route) :
    parse d (WriterBody.input t) r = N3xIntent.read d.resolve t r := by
  cases r <;> rfl

theorem decoded (body : WriterBody.decode d.users b.1 b.2 = some (WriterBody.input t))
    (address : t.address = h.address) (who : d.resolve.account (d.users b.1).account = some actor)
    (name : t.signature.root = r.name) (args : N3xIntent.read d.resolve t r = some i) :
    decode d h b = some (actor,i) := by
  have addr : (WriterBody.input t).address = h.address := address
  have entry : (WriterBody.input t).signature.root = r.name := name
  simp only [decode,body,addr,who,entry,N3xIntent.named,read,args,ite_true,Option.bind_eq_bind,
    Option.bind_some]
  rfl

def outgoing (h : Hub n) (w : Fin n) (coin : Asset) (actor : Fin n) : Input n → Nat
  | .deposit x y z => if w = actor then totalAt h.config.hub coin x y z else 0
  | .burn q => if h.config.hub.token = coin then if w = actor then q else 0 else 0
  | _ => 0

def cap (d : Policy n) (h : Hub n) (w : Fin n) (coin : Asset) (b : Body) : Nat :=
  match decode d h b with
  | some (actor,i) => outgoing h w coin actor i
  | none => 0

def incoming (h : Hub n) (u : Cursor) (w : Fin n) (coin : Asset) (actor : Fin n) : Input n → Nat
  | .deposit x y z =>
    if h.config.hub.token = coin then if w = actor then minted h.config x y z else 0 else 0
  | .burn q =>
    let a := amounts h.config u.book q
    if w = actor then totalAt h.config.hub coin a.1 a.2.1 a.2.2 else 0
  | .claimFees recipient =>
    let s := u.book.basket
    if w = recipient then totalAt h.config.hub coin s.a.fees s.b.fees s.c.fees else 0
  | .tolerance _ => 0

/-- The token is separate from collateral. Different collateral legs can
    still use the same definition, so their quantities must be added. -/
def Distinct (h : Hub n) : Prop :=
  h.config.hub.token ≠ h.config.hub.a ∧ h.config.hub.token ≠ h.config.hub.b ∧
    h.config.hub.token ≠ h.config.hub.c

theorem unilateral (separate : Distinct h) (u : Cursor) (w : Fin n) (coin : Asset)
    (actor : Fin n) (i : Input n) :
    outgoing h w coin actor i = 0 ∨ incoming h u w coin actor i = 0 := by
  obtain ⟨a,b,c⟩ := separate
  by_cases token : h.config.hub.token = coin
  · subst coin
    cases i <;> simp [outgoing,incoming,totalAt,a.symm,b.symm,c.symm]
  cases i <;> simp [outgoing,incoming,token]

end SoraSwap.N3xTerms

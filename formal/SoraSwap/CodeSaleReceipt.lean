/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSaleIssue
import SoraSwap.SalePosted

/-!
Connect a modeled applied create_token_sale to the local compiled
registration and mint. Ticket decoding, storage identity and the three
registration constants are explicit interpretation assumptions. The
posted sale proof supplies the ledger effects and single issuance.
-/
namespace SoraSwap.CodeSaleReceipt
open PostedHistory (Policy)
open SalePosted (Applied Ready Manager State)
open CodePolicy (Loaded)
open CodeSaleIssue (Run field account Keeps Complete observed)
open CodeSale (registration issuance Verified)
open CodeOrigins (Bound)

variable {α : Type} {n : Nat}
  {c : Manager n} {d : Policy n} {a : AssetPermit.Approval n}
  {s z : State n} {call : MultiSigner.Call n} {actor : Fin n} {id : Nat}
  {x : Loaded} {r : Run α String} {prior : List Nat}

structure Linked (d : Policy n) (c : Manager n) (a : AssetPermit.Approval n)
    (r : Run α String) : Prop where
  domain : a.ticket.args.lookup "owning_domain" = some (r.view (field r .domain))
  asset : a.ticket.args.lookup "sale_asset" = some (r.view (field r .asset))
  supply : a.ticket.args.lookup "initial_supply" = some (r.view (field r .supply))
  factory : d.resolve.account (r.view (account r)) = some c.factory.account
  name : r.view (r.register.literal 99) = "SALE"
  scale : r.view (r.register.number 29) = "NumericSpec::fractional(28)"
  once : r.view (r.register.number 1) = "Mintable::Once"

theorem receipt (ok : Verified x) (reg : Bound x registration) (mint : Bound x issuance)
    (valid : Complete x prior r) (init : Ready c s)
    (applied : Applied d c s call z a .create actor (.create id)) (input : Linked d c a r) :
    let terms := c.factory.terms id
    actor = c.owner ∧ (a.ticket.fields "authority").bind d.resolve.account = some actor ∧
    ∃ token factory, d.resolve.asset token = some terms.token ∧
      d.resolve.account factory = some c.factory.account ∧
      observed x prior r =
        (some [token,"SALE","NumericSpec::fractional(28)","Mintable::Once",c.domain id],
         some [factory,token,AssetNumber.magnitude terms.supply]) ∧
      call.inv.ops = SaleIssuance.Projection.issue terms ∧
      z.ledger.supply terms.token = terms.supply ∧
      z.ledger.balance terms.token c.factory.account = terms.claims + terms.seed ∧
      z.ledger.balance terms.token terms.treasury = terms.supply - terms.claims - terms.seed ∧
      z.ledger.policy terms.token = .closed := by
  have data := applied.fields
  rw [SalePosted.Fields] at data
  obtain ⟨_,domain,token,_,_,supply,_⟩ := data
  rw [SalePosted.asset,input.asset,Option.bind_some] at token
  have domainEq := Option.some.inj (input.domain.symm.trans domain)
  have supplyEq := Option.some.inj (input.supply.symm.trans supply)
  obtain ⟨who,_,_,_,ledger⟩ := applied.effect.issuance init
  refine ⟨who,applied.authority,r.view (field r .asset),r.view (account r),token,input.factory,?_,ledger⟩
  rw [CodeSaleIssue.complete ok reg mint r valid]
  simp [CodeSaleIssue.registrationArgs,CodeSaleIssue.mintArgs,domainEq,supplyEq,
    input.name,input.scale,input.once]

end SoraSwap.CodeSaleReceipt

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SalePosted
import SoraSwap.AssetRoutes
import SoraSwap.SiteMachine

/-! Recover the register, mint and optional treasury transfer from three
    signed quantities. Connect this word to the projected path language
    and to the irreversible mint closure of the checked sale book. -/
namespace SoraSwap.SaleBranches
open SalePosted
open AssetPath (Site Runs)
open SaleIssuance.Projection (issue)
open PostedHistory (Batch Policy Approved)
open AssetIntent (Ticket)
open Ledger (Op)

variable {n : Nat} {c : Manager n} {s z : State n} {d : Policy n} {b : Batch n}
  {actor : Fin n} {id now : Nat} {ops : List (Op n)} {t : Ticket}

def root := Route.create.name
def body := AssetRoutes.«launchpad.sale_factory.create_token_sale»

def word (pay : Bool) : List Site :=
  [⟨[root],0,.register⟩,⟨[root],1,.mint⟩] ++
    if pay then [⟨["launchpad.sale_factory.move_asset_if_needed#0",root],0,.transfer⟩] else []

def recover (t : Ticket) : Option (List Site) := do
  guard (t.signature.root = root)
  let q ← quantity t "initial_supply"
  let claims ← quantity t "claim_inventory"
  let seed ← quantity t "seed_inventory"
  guard (0 < q ∧ claims + seed ≤ q)
  return word (decide (claims + seed < q))

theorem paths (w : List Site) :
    Runs root body w ↔ w = word true ∨ w = word false := by
  have enum : SiteMachine.words root body = [word true,word false] := by decide +kernel
  rw [← SiteMachine.words_iff,enum]
  simp

theorem unique (u : SaleIssuance.Terms n) (w : List Site) :
    Runs root body w ∧ w.length = (issue u).length ↔
      w = word (decide (u.claims + u.seed < u.supply)) := by
  rw [paths]
  by_cases pay : u.claims + u.seed < u.supply
  · have h : u.supply - u.claims - u.seed > 0 := by omega
    simp [issue,h,pay]; grind [word]
  have h : ¬u.supply - u.claims - u.seed > 0 := by omega
  simp [issue,h,pay]; grind [word]

def Exact (t : Ticket) (u : SaleIssuance.Terms n) (ops : List (Op n)) (l : Ledger.State n) :=
  let w := word (decide (u.claims + u.seed < u.supply))
  ops = issue u ∧ recover t = some w ∧ Runs root body w ∧ w.length = ops.length ∧
  (∀ v, Runs root body v → v.length = ops.length → v = w) ∧
  l.balance u.token u.factory = u.claims + u.seed ∧
  l.balance u.token u.treasury = u.supply - u.claims - u.seed ∧
  l.supply u.token = u.supply ∧ l.policy u.token = .closed ∧
  ∀ auth xs, (Ledger.commit auth l xs).policy u.token = .closed ∧
    (Ledger.commit auth l xs).supply u.token ≤ u.supply

theorem issued (backed : Ledger.Backed s.ledger) (name : t.signature.root = root)
    (supply : quantity t "initial_supply" = some (c.factory.terms id).supply)
    (claims : quantity t "claim_inventory" = some (c.factory.terms id).claims)
    (seed : quantity t "seed_inventory" = some (c.factory.terms id).seed)
    (step : Effect c s actor now (.create id) z ops) :
    actor = c.owner ∧ Exact t (c.factory.terms id) ops z.ledger := by
  cases step with
  | create _ who _ _ ok =>
    obtain ⟨yes,_,init,amount⟩ := SaleIssuance.accepted ok
    obtain ⟨_,_,_,minted,held,paid,closed⟩ := SaleIssuance.issuance ok backed
    have args := of_decide_eq_true yes
    rw [init] at held
    rw [amount] at minted
    obtain ⟨run,width⟩ := (unique (c.factory.terms id) _).mpr rfl
    refine ⟨who,rfl,?_,run,width,fun w h e => (unique _ _).mp ⟨h,e⟩,held,paid,minted,closed,
      SaleIssuance.no_reissuance ok backed⟩
    simp [recover,guard,name,supply,claims,seed,args.2.1,args.2.2.1]

theorem inputs {ρ : AssetInstruction.Resolution n} {i : Action}
    (input : SalePosted.read c ρ t .create = some i) :
    ∃ k, i = .create k ∧ quantity t "initial_supply" = some (c.factory.terms k).supply ∧
      quantity t "claim_inventory" = some (c.factory.terms k).claims ∧
      quantity t "seed_inventory" = some (c.factory.terms k).seed := by
  unfold SalePosted.read at input
  obtain ⟨k,_,check⟩ := Option.bind_eq_some_iff.mp input
  dsimp only at check
  split at check
  · rename_i args
    obtain ⟨_,_,_,_,supply,claims,seed,_⟩ := args
    exact ⟨k,(Option.some.inj check).symm,supply,claims,seed⟩
  contradiction

theorem posted (backed : Ledger.Backed s.ledger) (name : b.name = root)
    (ok : step d c s b = some z) :
    ∃ a id, Approved d b a ∧ d.resolve.account (d.users a.ticket.key).account = some c.owner ∧
      read c d.resolve a.ticket .create = some (.create id) ∧
      Exact a.ticket (c.factory.terms id) b.ops z.ledger := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  rw [name,show route root = some .create by decide +kernel] at path
  have routeEq : r = .create := (Option.some.inj path).symm
  subst r
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨plan,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨k,rfl,supply,claims,seed⟩ := inputs input
  split at rest
  · rename_i guards
    obtain ⟨_,_,_,ops⟩ := guards
    cases rest
    have approved := PostedHistory.lookup_iff.mp look
    obtain ⟨_,_,_,declared,_⟩ := PostedHistory.lookup_iff.mp look
    obtain ⟨owner,result⟩ := issued backed (declared.trans name) supply claims seed plan.effect
    refine ⟨a,k,approved,owner ▸ who,input,?_⟩
    rw [ops]
    exact result
  contradiction

end SoraSwap.SaleBranches

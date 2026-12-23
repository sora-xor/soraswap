/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedPosted

/-!
Net postconditions for the three launchpad calls with nested deposits.
The equations quantify over all balances. They omit the executor's
intermediate credits and debits because these cancel in both assets.
-/
namespace SoraSwap.SeedPostconditions

open SeedPosted (Manager State Action Route Applied Checked stage stagePair depositPair order path)
open Accounting (sumFor exact_batch)
open AuctionSettlement.Projection (leg)
open MultiSigner (Step ledger)
open PostedHistory (Policy scan posted)
open AssetPermit (Approval)
open Ledger (Asset debit credit issued destroyed)

variable {n : Nat}

def part (coin : Asset) (who account : Fin n) (asset : Asset) (amount : Nat) :=
  if asset = coin then (if who = account then amount else 0) else 0

def pair (c : Manager n) (coin : Asset) (who account : Fin n) (u w : Nat) :=
  part coin who account c.base u + part coin who account c.quote w

def Net (c : Manager n) (before after : Ledger.State n)
    (actor treasury : Fin n) (u w top remainder : Nat) :=
  after.supply = before.supply ∧ ∀ coin who,
    after.balance coin who + pair c coin who c.factory.account u w +
      part coin who actor c.quote top + part coin who c.factory.account c.base remainder =
    before.balance coin who + pair c coin who c.vault u w +
      part coin who c.factory.account c.quote top + part coin who treasury c.base remainder

variable {c : Manager n} {s v : State n} {x : MultiSigner.Call n}
  {d : Policy n} {a : Approval n} {r : Route} {actor : Fin n} {i : Action}
  {u w top remainder id : Nat} {claim : Option Nat}

private theorem append (coin : Asset) (f : Ledger.Action n → Nat) (l r : List (Ledger.Op n)) :
    sumFor coin f (l ++ r) = sumFor coin f l + sumFor coin f r := by
  simp [sumFor,List.sum_append]

private theorem debited (coin : Asset) (who src dst : Fin n) (asset : Asset) (q : Nat) :
    sumFor coin (debit who) (leg src dst asset q) = part coin who src asset q := by
  by_cases eq : q = 0 <;> simp [sumFor,leg,Nat.pos_iff_ne_zero,eq,debit,part]

private theorem credited (coin : Asset) (who src dst : Fin n) (asset : Asset) (q : Nat) :
    sumFor coin (credit who) (leg src dst asset q) = part coin who dst asset q := by
  by_cases eq : q = 0 <;> simp [sumFor,leg,Nat.pos_iff_ne_zero,eq,credit,part]

private theorem minted (coin : Asset) (src dst : Fin n) (asset : Asset) (q : Nat) :
    sumFor coin issued (leg src dst asset q) = 0 := by
  by_cases eq : q = 0 <;> simp [sumFor,leg,Nat.pos_iff_ne_zero,eq,issued]

private theorem burned (coin : Asset) (src dst : Fin n) (asset : Asset) (q : Nat) :
    sumFor coin destroyed (leg src dst asset q) = 0 := by
  by_cases eq : q = 0 <;> simp [sumFor,leg,Nat.pos_iff_ne_zero,eq,destroyed]

theorem journal {before after : Ledger.State n} {treasury : Fin n} {auth : Ledger.Admit n}
    (ok : Ledger.run auth before (leg actor c.factory.account c.quote top ++
      (stagePair c u w ++ (depositPair c u w ++ leg c.factory.account treasury c.base remainder))) =
      some after) :
    Net c before after actor treasury u w top remainder := by
  constructor
  · funext coin
    simpa only [stagePair,depositPair,Liquidity.Projection.pair,append,minted,burned,Nat.add_zero]
      using (exact_batch coin actor ok).2
  · intro coin who
    have eq := (exact_batch coin who ok).1
    simp only [stagePair,depositPair,Liquidity.Projection.pair,append,debited,credited] at eq
    unfold pair
    omega

theorem direct (app : Applied d c s x v a r actor (.direct u w)) :
    x.inv.entry.name = "launchpad.liquidity_executor.seed_liquidity" ∧
    Net c s.ledger v.ledger actor actor u w 0 0 := by
  have fields := app.fields
  have name := app.entry
  cases r <;> simp [SeedPosted.Fields] at fields
  refine ⟨name,journal (auth := x.inv.auth) ?_⟩
  have actual := app.actual
  rw [app.direct.2.2.2.1] at actual
  simpa only [show ∀ (fromAcct toAcct : Fin n) coin, leg fromAcct toAcct coin 0 = [] by
    intros; simp [leg],List.nil_append,List.append_nil] using actual

theorem proceeds {b : SaleLifecycle.Projection.Book} {now : Nat}
    (prepared : stage c s id actor now claim = some b) :
    (b.sale id).raised = (s.sales.sale id).raised := by
  cases claim with
  | none => cases prepared; rfl
  | some q =>
    simp only [stage,SaleInventory.Projection.prepare,SaleLifecycle.Projection.request,ite_true] at prepared
    split at prepared
    · split at prepared
      · split at prepared
        · cases prepared
          simp only [SaleLifecycle.Projection.closeAt]
          split
          · rename_i eq
            rw [← eq]
            rfl
          · rfl
        · contradiction
      · cases prepared; rfl
    · contradiction

def Activation (c : Manager n) (s v : State n) (actor : Fin n) (id q : Nat) :=
  ∃ u w remainder,
    c.plans id = some (u,w) ∧ u + remainder = (s.sales.sale id).raised ∧
    Net c s.ledger v.ledger actor (c.factory.terms id).treasury u w q remainder

theorem activation (app : Applied d c s x v a r actor (.sale id claim)) :
    Activation c s v actor id (claim.getD 0) := by
  obtain ⟨_,choice,_⟩ := app.chosen
  have actual := app.actual
  generalize ops : x.inv.ops = lines at choice
  cases choice with
  | @sale _ _ u w b m _ plan before permit _ =>
    obtain ⟨_,payment,token,_,_,_,_,funds,_⟩ := SaleActivation.guards permit
    have value := proceeds before
    simp only [path,order,SeedPosted.extra_eq] at payment token funds
    rw [ops] at actual
    simp only [SeedPosted.journal,SeedPosted.refill,order,SaleActivation.Projection.proceeds,
      payment,token,SeedPosted.extra_eq] at actual
    refine ⟨u,w,_,plan,?_,journal actual⟩
    exact (Nat.add_sub_of_le funds).trans value

theorem seed (app : Applied d c s x v a r actor (.sale id none)) :
    x.inv.entry.name = "launchpad.sale_factory.seed_liquidity" ∧ Activation c s v actor id 0 := by
  have fields := app.fields
  have name := app.entry
  have result := activation app
  cases r <;> simp [SeedPosted.Fields] at fields
  exact ⟨name,result⟩

theorem finalize (app : Applied d c s x v a r actor (.sale id (some top))) :
    x.inv.entry.name = "launchpad.sale_factory.finalize_sale_activation" ∧
    Activation c s v actor id top := by
  have fields := app.fields
  have name := app.entry
  have result := activation app
  cases r <;> simp [SeedPosted.Fields] at fields
  exact ⟨name,result⟩

def Post (c : Manager n) (s v : State n) (x : MultiSigner.Call n) (actor : Fin n) : Action → Prop
  | .direct u w =>
    x.inv.entry.name = "launchpad.liquidity_executor.seed_liquidity" ∧
    Net c s.ledger v.ledger actor actor u w 0 0
  | .sale id none =>
    x.inv.entry.name = "launchpad.sale_factory.seed_liquidity" ∧ Activation c s v actor id 0
  | .sale id (some q) =>
    x.inv.entry.name = "launchpad.sale_factory.finalize_sale_activation" ∧ Activation c s v actor id q

theorem post (app : Applied d c s x v a r actor i) : Post c s v x actor i := by
  cases i with
  | direct => exact direct app
  | sale id claim =>
    cases claim with
    | none => exact seed app
    | some => exact finalize app

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)} {start z : State n}

theorem each (ok : Checked d c start xs z) :
    ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ s v a route actor i, scan (SeedPosted.step d c) start (posted start.ledger l) = some s ∧
      SeedPosted.step d c s (PostedHistory.batch x) = some v ∧
      scan (SeedPosted.step d c) v (posted t r) = some z ∧
      s.ledger = ledger start.ledger l ∧ v.ledger = t ∧
      Applied d c s x v a route actor i ∧ Post c s v x actor i := by
  intro l x r t split ran active
  obtain ⟨s,v,a,route,actor,i,pre,one,last,first,final,app,_⟩ := ok.each l x r t split ran active
  exact ⟨s,v,a,route,actor,i,pre,one,last,first.ledger,final.ledger,app,post app⟩

end SoraSwap.SeedPostconditions

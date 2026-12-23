/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmDebit
import SoraSwap.BodyBook

/-!
Aggregate posted farm debits across every signing key resolving to one
wallet. Compute the allowance from distinct (key, HTTP body) pairs in
the actual browser observations. A positive loss can consume a pair
only after that pair was sent, unless an alternative signing event is
present. Successful repetitions, including those with identical fields,
are separate charges. A failed retry consumes nothing.
-/
namespace SoraSwap.FarmAllowance
open BodyBook (Body label book paid membership browser bounded duplicate)
open FarmCalls (Snapshot)
open FarmPosted (Manager Ready clean step)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open Ledger (Asset State)
open PostedHistory (Policy scan posted)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {start z : Snapshot n} {xs front back : List (Step p n)} {x : Call n}
  {wallet : Fin n} {coin : Asset} {s : State n}

def limit (d : Policy n) (c : Manager n) (wallet : Fin n) (coin : Asset) (b : Body) : Nat :=
  if (BodyCodec.decode b.2) "contract_address" = some c.address ∧
      d.resolve.account (d.users b.1).account = some wallet then
    match FarmTicket.decode d b.1 b.2 with
    | some (who,.stake,.stake _ q) => if who = wallet ∧ coin = c.venue.principal then q else 0
    | some (who,.fund,.fundRewards q) => if who = wallet ∧ coin = c.venue.reward then q else 0
    | _ => 0
  else 0

def budget (d : Policy n) (c : Manager n) (wallet : Fin n) (coin : Asset) (xs : List (Step p n)) :=
  ((book xs).map (limit d c wallet coin)).sum

def charges (s : State n) (wallet : Fin n) (coin : Asset) : List (Step p n) → List Body
  | [] => []
  | .observe _ :: rest => charges s wallet coin rest
  | .invoke x :: rest =>
    let t := paid s x
    let later := charges t wallet coin rest
    if t.balance coin wallet < s.balance coin wallet then (label x).toList ++ later else later

def Loss (s : State n) (wallet : Fin n) (coin : Asset) (x : Call n) :=
  (paid s x).balance coin wallet < s.balance coin wallet

/-- The alternative must concern a successful debit of this wallet and
    asset. A disclosure after that invocation cannot be its witness. -/
def Other (d : Policy n) (s : State n) (wallet : Fin n) (coin : Asset) (xs : List (Step p n)) : Prop :=
  ∃ l x r k req, xs = l ++ .invoke x :: r ∧ Loss (ledger s l) wallet coin x ∧
    x.tag = some (k,req) ∧ d.resolve.account (d.users k).account = some wallet ∧
    SignedBudget.Alternative (MultiSigner.signer d.users k) (MultiSigner.project k l) req

def Accounted (s : State n) (wallet : Fin n) (coin : Asset) (xs : List (Step p n))
    (ls : List Body) (price : Body → Nat) : Prop :=
  ∀ l x r, xs = l ++ .invoke x :: r → Loss (ledger s l) wallet coin x →
    ∃ b, label x = some b ∧ b ∈ ls ∧
      price b = (ledger s l).balance coin wallet - (paid (ledger s l) x).balance coin wallet

theorem earlier {key : Nat} {req : CanonicalRequest.Accepted}
    {m : FarmJournal.Method} {action : FarmCalls.Action}
    (split : xs = front ++ .invoke x :: back)
    (sent : FarmTicket.Released d front key req wallet m action) :
    (key,req.val.body) ∈ book xs := by
  obtain ⟨delivery,sig,mem,same,_⟩ := sent
  unfold book
  rw [membership,List.mem_filterMap]
  refine ⟨.send key (.browser delivery),?_,?_⟩
  · simp [split,MultiSigner.events] at mem ⊢
    exact .inl mem
  simp [browser,same]

theorem accounted (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : wallet ≠ c.venue.treasury) (ordinary : ¬ Other d start.ledger wallet coin xs) :
    Accounted start.ledger wallet coin xs (book xs) (limit d c wallet coin) := by
  intro l y r split loss
  obtain ⟨s,v,a,m,i,req,_,_,app,_,_,why,account,tag,same,input,cause⟩ :=
    FarmDebit.charged initial ok timed codec split away loss
  rcases cause with other | sent
  · exact False.elim (ordinary ⟨l,y,r,_,_,split,loss,tag,account,other⟩)
  refine ⟨(a.ticket.key,req.val.body),by simp [label,tag],earlier split sent,?_⟩
  have address := app.address
  unfold AssetIntent.Ticket.fields at address
  rw [same] at address
  rcases why with ⟨coinEq,rfl,rfl⟩ | ⟨coinEq,rfl,_,_,rfl,_⟩ <;>
    simp [limit,address,account,input,coinEq,paid]

theorem balance {ls : List Body} {price : Body → Nat}
    (all : Accounted s wallet coin xs ls price) :
    s.balance coin wallet ≤ (ledger s xs).balance coin wallet +
      ((charges s wallet coin xs).map price).sum ∧
      ∀ b ∈ charges s wallet coin xs, b ∈ ls := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _,fun _ mem => by contradiction⟩
  | cons e rest ih =>
    cases e with
    | observe event =>
      apply ih
      intro l x r split loss
      exact all (.observe event :: l) x r (by rw [split]; rfl) loss
    | invoke x =>
      let t := paid s x
      have tail : Accounted t wallet coin rest ls price := by
        intro l y r split loss
        exact all (.invoke x :: l) y r (by rw [split]; rfl) loss
      obtain ⟨later,seen⟩ := ih tail
      change s.balance coin wallet ≤ (ledger t rest).balance coin wallet + _ ∧ _
      rw [charges]
      rw [show paid s x = t from rfl]
      by_cases loss : t.balance coin wallet < s.balance coin wallet
      · obtain ⟨b,tag,mem,cost⟩ := all [] x rest rfl loss
        change price b = s.balance coin wallet - t.balance coin wallet at cost
        simp only [tag,Option.toList_some,List.cons_append,List.nil_append]
        rw [ite_eq_left loss,List.map_cons,List.sum_cons]
        exact ⟨by omega,fun y h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ mem) (seen y)⟩
      rw [ite_eq_right loss]
      exact ⟨by omega,seen⟩

theorem within (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : wallet ≠ c.venue.treasury) (ordinary : ¬ Other d start.ledger wallet coin xs)
    (once : (charges start.ledger wallet coin xs).Nodup) :
    start.ledger.balance coin wallet ≤ (ledger start.ledger xs).balance coin wallet +
      budget d c wallet coin xs := by
  obtain ⟨cash,seen⟩ := balance (accounted initial ok timed codec away ordinary)
  exact Nat.le_trans cash (Nat.add_le_add_left (bounded _ _ _ once seen) _)

theorem excess (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : wallet ≠ c.venue.treasury)
    (over : (ledger start.ledger xs).balance coin wallet + budget d c wallet coin xs <
      start.ledger.balance coin wallet) :
    Other d start.ledger wallet coin xs ∨
      ∃ l b m r, charges start.ledger wallet coin xs = l ++ b :: m ++ b :: r := by
  by_cases other : Other d start.ledger wallet coin xs
  · exact .inl other
  exact .inr (duplicate _ fun once =>
    Nat.not_le_of_gt over (within initial ok timed codec away other once))

end SoraSwap.FarmAllowance

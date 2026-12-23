/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmRefinement
import SoraSwap.FarmTicket

/-!
From a non-treasury wallet's actual loss, recover the amount, actor,
signed action and its operational effect. The two assets may coincide.
An invocation tag, a payment list and a successful ledger run are all
conclusions of this proof. The posted interval and timing assumptions
are those of FarmTicket.checked.
-/
namespace SoraSwap.FarmDebit
open FarmCalls (Snapshot Action address)
open FarmPosted (Manager Ready clean step)
open FarmJournal (Method operation)
open PostedHistory (Policy scan posted)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open Ledger (Asset State)
open FarmTicket (decode Released)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {start z : Snapshot n} {xs front back : List (Step p n)} {x : Call n}
  {wallet : Fin n} {coin : Asset} {s t : State n}

/-- The label and amount must also agree with the actual financial effect.
    Only a stake has a position. The owner and slot survive later calls. -/
def Purpose (c : Manager n) (v z : Snapshot n) (wallet : Fin n) (coin : Asset)
    (amount : Nat) (method : Method) (action : Action) : Prop :=
  (coin = c.venue.reward ∧ method = .fund ∧ action = .fundRewards amount) ∨
  (coin = c.venue.principal ∧ method = .stake ∧ ∃ key j,
    action = .stake key amount ∧ address v.positions key = some (wallet,j) ∧
    address z.positions key = some (wallet,j))

def Evidence (d : Policy n) (c : Manager n) (start z : Snapshot n) (front : List (Step p n))
    (x : Call n) (wallet : Fin n) (coin : Asset) : Prop :=
  let before := ledger start.ledger front
  let after := Ledger.commit x.inv.auth before x.inv.ops
  let q := before.balance coin wallet - after.balance coin wallet
  ∃ s v a method action req,
    FarmPosted.At c start s before ∧ v.ledger = after ∧
    FarmPosted.Applied d c s x v a method wallet action q ∧
    (let r : FarmCalls.Request n := ⟨c.now a.ticket,wallet,x.inv.auth,action⟩
     FarmProgram.invoke c.venue s r = .accepted v (FarmRefinement.value c.venue s r)) ∧
    FarmPrecision.Covered c.venue c.origin v ∧
    Purpose c v z wallet coin q method action ∧
    d.resolve.account (d.users a.ticket.key).account = some wallet ∧
    x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val ∧
    decode d a.ticket.key req.val.body = some (wallet,method,action) ∧
    (SignedBudget.Alternative (MultiSigner.signer d.users a.ticket.key)
      (MultiSigner.project a.ticket.key front) req ∨ Released d front a.ticket.key req wallet method action)

private theorem single {auth : Ledger.Admit n} {o : Ledger.Op n}
    (ran : Ledger.run auth s [o] = some t) (loss : t.balance coin wallet < s.balance coin wallet) :
    coin = o.asset ∧
      t.balance coin wallet + Ledger.debit wallet o.action =
        s.balance coin wallet + Ledger.credit wallet o.action := by
  have ok : Ledger.step auth s o = some t := by
    simp only [Ledger.run] at ran
    simpa using ran
  by_cases same : coin = o.asset
  · subst coin
    exact ⟨rfl,((Ledger.exact_step ok).2.1 wallet).2⟩
  rw [(Ledger.frame ok coin same).2.2] at loss
  omega

theorem paid {actor : Fin n} {method : Method} {q : Nat} {auth : Ledger.Admit n}
    (away : wallet ≠ c.venue.treasury)
    (ran : Ledger.run auth s [operation c.venue ⟨method,actor,q,auth⟩] = some t)
    (loss : t.balance coin wallet < s.balance coin wallet) :
    actor = wallet ∧ q = s.balance coin wallet - t.balance coin wallet ∧
      ((method = .fund ∧ coin = c.venue.reward) ∨ (method = .stake ∧ coin = c.venue.principal)) := by
  obtain ⟨asset,eq⟩ := single ran loss
  cases method <;> simp [operation,Ledger.debit,Ledger.credit,away] at asset eq ⊢
  all_goals split at eq <;> simp_all <;> omega

theorem charged (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : xs = front ++ .invoke x :: back) (away : wallet ≠ c.venue.treasury)
    (loss : (Ledger.commit x.inv.auth (ledger start.ledger front) x.inv.ops).balance coin wallet <
      (ledger start.ledger front).balance coin wallet) :
    Evidence d c start z front x wallet coin := by
  have active : x.inv.ops ≠ [] := by
    intro empty
    simp [Ledger.commit,empty,Ledger.run] at loss
  unfold Ledger.commit at loss
  cases ran : Ledger.run x.inv.auth (ledger start.ledger front) x.inv.ops with
  | none => simp [ran] at loss
  | some out =>
    simp only [ran,Option.getD_some] at loss
    obtain ⟨s,v,a,m,u,i,q,req,atCall,close,app,tag,submitted,input,amount,named,source⟩ :=
      FarmTicket.checked initial ok timed codec split ran active
    have one := ran
    rw [app.payment] at one
    obtain ⟨rfl,rfl,path⟩ := paid away one loss
    obtain ⟨invoked,covered⟩ := FarmRefinement.applied atCall.1 app
    simp only [Evidence,Ledger.commit,ran,Option.getD_some]
    have authority := app.authority
    obtain ⟨_,_,_,_,issued⟩ := app.approved
    rw [issued.valid.authority] at authority
    refine ⟨s,v,a,m,i,req,atCall,close,app,invoked,covered,?_,authority,tag,submitted,input,source⟩
    have fields := app.fields
    rcases path with ⟨rfl,asset⟩ | ⟨rfl,asset⟩
    · have price := (amount (by decide)).1
      cases i <;> try contradiction
      cases price
      exact .inl ⟨asset,rfl,rfl⟩
    have price := (amount (by decide)).1
    cases i <;> try contradiction
    rename_i key quantity
    cases price
    obtain ⟨j,first,last⟩ := named key rfl
    exact .inr ⟨asset,rfl,key,j,rfl,first,last⟩

private theorem fall (s : State n) (xs : List (Step p n))
    (loss : (ledger s xs).balance coin wallet < s.balance coin wallet) :
    ∃ front x back, xs = front ++ .invoke x :: back ∧
      (Ledger.commit x.inv.auth (ledger s front) x.inv.ops).balance coin wallet <
        (ledger s front).balance coin wallet := by
  induction xs generalizing s with
  | nil => simp [ledger,MultiSigner.invocations,AssetTrace.execute] at loss
  | cons head tail ih =>
    cases head with
    | observe e =>
      obtain ⟨l,x,r,eq,less⟩ := ih s loss
      exact ⟨.observe e :: l,x,r,by rw [eq]; rfl,less⟩
    | invoke x =>
      let t := Ledger.commit x.inv.auth s x.inv.ops
      by_cases now : t.balance coin wallet < s.balance coin wallet
      · exact ⟨[],x,tail,rfl,now⟩
      change (ledger t tail).balance coin wallet < s.balance coin wallet at loss
      obtain ⟨l,y,r,eq,less⟩ := ih t (by omega)
      exact ⟨.invoke x :: l,y,r,by rw [eq]; rfl,less⟩

/-- A net wallet loss implies an actual signed debit somewhere in the
    interval. There need not be a caller-supplied tag on every input. -/
theorem net_loss (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : wallet ≠ c.venue.treasury)
    (loss : (ledger start.ledger xs).balance coin wallet < start.ledger.balance coin wallet) :
    ∃ front x back, xs = front ++ .invoke x :: back ∧ Evidence d c start z front x wallet coin := by
  obtain ⟨l,x,r,split,less⟩ := fall start.ledger xs loss
  exact ⟨l,x,r,split,charged initial ok timed codec split away less⟩

/-- Only keys resolving to this wallet need be quiet. Other accounts may
    authorize arbitrary farm activity. Later events cannot justify an earlier debit. -/
theorem quiet (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : wallet ≠ c.venue.treasury)
    (silent : ∀ front x back, xs = front ++ .invoke x :: back →
      ∀ k, d.resolve.account (d.users k).account = some wallet →
        .exposeKey k ∉ MultiSigner.events front ∧
        ∀ e, .send k e ∉ MultiSigner.events front) (asset : Asset) :
    start.ledger.balance asset wallet ≤ (ledger start.ledger xs).balance asset wallet := by
  apply Nat.le_of_not_gt
  intro loss
  obtain ⟨l,x,r,split,ev⟩ := net_loss initial ok timed codec away loss
  obtain ⟨s,v,a,m,i,req,_,_,_,_,_,_,walletKey,_,_,_,cause⟩ := ev
  obtain ⟨hidden,unsent⟩ := silent l x r split a.ticket.key walletKey
  rcases cause with ⟨before,e,after,sig,whereAt,_,why,_⟩ | ⟨_,_,sent,_⟩
  · rw [MultiSigner.observations] at whereAt
    have member : e ∈ MultiSigner.events l := by rw [whereAt]; simp
    rcases why with rfl | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact hidden member
    · exact unsent _ member
    · exact unsent _ member
  exact unsent _ sent

end SoraSwap.FarmDebit

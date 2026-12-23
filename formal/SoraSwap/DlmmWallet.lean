/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmCash
import SoraSwap.WalletBounds
import SoraSwap.PostedChange

/-!
Who can change an external wallet in a checked DLMM history? Include
credits as well as debits. A denied or empty batch cannot be the witness.
-/
namespace SoraSwap.DlmmWallet
open LiquidityPosted (Manager Ready State step)
open PostedHistory (Policy scan posted batch Approved)
open BodyBook (paid label)
open MultiSigner (Call Step ledger)
open Ledger (Asset)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {start z : State n}
  {w : Fin n} {x : Call n} {xs l r : List (Step p n)} {a : Asset}

def Changed (s : Ledger.State n) (x : Call n) (w : Fin n) (a : Asset) :=
  s.balance a w ≠ (paid s x).balance a w

def Evidence (d : Policy n) (c : Manager n) (s : Ledger.State n) (x : Call n) (w : Fin n) : Prop :=
  ∃ approval req i, Approved d (batch x) approval ∧
    d.resolve.account (d.users approval.ticket.key).account = some w ∧
    x.tag = some (approval.ticket.key,req) ∧ approval.ticket.request = req.val ∧
    approval.ticket.signature.root = x.inv.entry.name ∧
    WriterBody.decode d.users approval.ticket.key req.val.body = some (WriterBody.input approval.ticket) ∧
    DlmmTerms.decode d c w (approval.ticket.key,req.val.body) = some i ∧
    DlmmCash.Cash c.pool.market.asset c.pool.market.vault s (paid s x) w i

theorem changed (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (away : w ≠ c.pool.market.vault) (split : xs = l ++ .invoke x :: r)
    (diff : Changed (ledger start.ledger l) x w a) :
    (∃ side, a = c.pool.market.asset side) ∧
    Evidence d c (ledger start.ledger l) x w := by
  let s := ledger start.ledger l
  have active : x.inv.ops ≠ [] := by
    intro empty
    simp [Changed,paid,Ledger.commit,empty,Ledger.run] at diff
  have ran : Ledger.run x.inv.auth s x.inv.ops = some (paid s x) := by
    unfold paid Ledger.commit
    cases h : Ledger.run x.inv.auth s x.inv.ops with
    | some t => rfl
    | none =>
      change Changed s x w a at diff
      simp [Changed,paid,Ledger.commit,h] at diff
  obtain ⟨u,v,_,_,_,⟨ready,left⟩,⟨_,right⟩,app⟩ :=
    (LiquidityPosted.verified initial ok).each l x r _ split ran active
  obtain ⟨approval,actor,i,approved,who,read,cash⟩ := DlmmCash.checked ready app
  rw [left,right] at cash
  have same : w = actor := by
    apply Decidable.byContradiction
    intro other
    exact diff (cash.bystander w other away a).symm
  subst actor
  have coin : ∃ side, a = c.pool.market.asset side := by
    by_cases base : a = c.pool.market.asset true
    · exact ⟨true,base⟩
    by_cases quote : a = c.pool.market.asset false
    · exact ⟨false,quote⟩
    exact False.elim (diff (congrFun (cash.other a base quote).symm w))
  obtain ⟨req,tag,body,entry,decoded⟩ := WriterBody.recovered approved
  refine ⟨coin,approval,req,i,approved,who,tag,body,entry,decoded,?_,cash⟩
  simp only [DlmmTerms.decode,who,ite_true,decoded,Option.bind_eq_bind,Option.bind_some,read]

/-- The first change to an external wallet balance has a prior signing
    event under a key resolving to that wallet. The event may predate
    many intervening calls and observations. -/
theorem origin (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.pool.market.vault)
    (diff : start.ledger.balance a w ≠ (ledger start.ledger xs).balance a w) :
    ∃ l x r approval req, xs = l ++ .invoke x :: r ∧
      (ledger start.ledger l).balance a w = start.ledger.balance a w ∧
      Changed (ledger start.ledger l) x w a ∧ Approved d (batch x) approval ∧
      x.tag = some (approval.ticket.key,req) ∧
      d.resolve.account (d.users approval.ticket.key).account = some w ∧
      (SignedBudget.Alternative (MultiSigner.signer d.users approval.ticket.key)
        (MultiSigner.project approval.ticket.key l) req ∨
        WriterBody.Released d.users l approval.ticket.key req (WriterBody.input approval.ticket)) := by
  have check := LiquidityPosted.verified initial ok
  rw [← check.closing.2] at diff
  obtain ⟨l,x,r,u,v,t,split,first,prior,moved,active,ran,one,_⟩ :=
    PostedChange.witness (fun y => y.ledger.balance a w) ok diff
  obtain ⟨u',v',startEq,stepEq,_,left,right,_⟩ := check.each l x r t split ran active
  cases Option.some.inj (startEq.symm.trans first)
  cases Option.some.inj (stepEq.symm.trans one)
  have delta : Changed (ledger start.ledger l) x w a := by
    unfold Changed paid Ledger.commit
    rw [ran,Option.getD_some,← right.2,← left.2]
    exact moved
  obtain ⟨_,approval,req,i,approved,who,tag,_,_,decoded,_⟩ := changed initial ok away split delta
  exact ⟨l,x,r,approval,req,split,by rw [← left.2]; exact prior,delta,approved,tag,who,
    WriterBody.origin timed (codec _) split tag decoded⟩

theorem quiet (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.pool.market.vault)
    (silent : ∀ l x r, xs = l ++ .invoke x :: r →
      ∀ k, d.resolve.account (d.users k).account = some w →
        .exposeKey k ∉ MultiSigner.events l ∧ ∀ e, .send k e ∉ MultiSigner.events l) (a : Asset) :
    (ledger start.ledger xs).balance a w = start.ledger.balance a w := by
  symm
  apply Decidable.byContradiction
  intro diff
  obtain ⟨l,x,r,approval,req,split,_,_,_,_,who,cause⟩ := origin initial ok timed codec away diff
  obtain ⟨hidden,unsent⟩ := silent l x r split approval.ticket.key who
  rcases cause with ⟨before,e,after,sig,whereAt,_,why,_⟩ | ⟨_,_,sent,_⟩
  · rw [MultiSigner.observations] at whereAt
    have member : e ∈ MultiSigner.events l := by rw [whereAt]; simp
    rcases why with rfl | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact hidden member
    · exact unsent _ member
    · exact unsent _ member
  exact unsent _ sent

end SoraSwap.DlmmWallet

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedChange
import SoraSwap.FarmDebit

/-!
Integrity of the stored position, independently of wallet debits.
The shared farm index can advance through another user's activity.
Stake, reward debt, carry debt, accrued, claimed and owner in this
position cannot be written by a successful call naming another position.
-/
namespace SoraSwap.FarmRecord
open FarmCalls (Request Snapshot Store Site find address attempt post Traced)
open FarmCustody (Venue)
open FarmPosted (Manager Ready clean step)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open PostedHistory (Policy scan posted)
open Staking.Farm (Position)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {v : Venue n}
  {s t start z : Snapshot n} {r : Request n} {xs : List (Step p n)} {key : String}
  {owner : Fin n} {slot : Nat}

def read (store : Store n) (key : String) :=
  (find key store).map fun pair => (pair.1,pair.2.position)

theorem registered (store : Store n) (key : String) (owner : Fin n) :
    (∃ row, read store key = some (owner,row)) ↔ ∃ j, address store key = some (owner,j) := by
  unfold read address
  cases find key store <;> simp

private theorem cons (k : String) (x : Fin n) (p : Position) (l : Store n) :
    read ((k,x,p) :: l) key = if key = k then some (x,p) else read l key := by
  by_cases same : key = k <;> simp [read,find,same,Function.comp_def]

theorem update (site : Site n) (k : String) (x : Fin n) (a b : Position) (other : key ≠ k) :
    read (site.write k x a) key = read (site.write k x b) key := by
  unfold Site.write
  induction site.left with
  | nil => simp [cons,other]
  | cons row rest ih =>
    obtain ⟨j,y,u⟩ := row
    simp only [List.cons_append,cons,ih]

private theorem paid {y : FarmJournal.Payment n} (ok : post v s y = some t) :
    t.positions = s.positions := by
  unfold post at ok
  split at ok
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  contradiction

theorem frame (ok : attempt v s r = some t) (other : FarmTicket.position r.action ≠ some key) :
    read s.positions key = read t.positions key := by
  unfold attempt at ok
  cases action : r.action <;> simp only [action] at ok
  · split at ok
    · cases ok; rfl
    contradiction
  · split at ok
    · rw [paid ok]
    contradiction
  · rename_i k q
    have diff : key ≠ k := by intro eq; apply other; rw [eq,action]; rfl
    split at ok
    · split at ok
      · rw [paid ok]
        simp [FarmCalls.resize,Site.write,cons,diff]
      · rename_i hit
        split at ok
        · rename_i same
          rw [paid ok]
          simp only [FarmCalls.resize]
          rw [FarmCalls.located hit,same]
          exact update _ _ _ _ _ diff
        contradiction
    contradiction
  all_goals
    split at ok
    · contradiction
    · rename_i hit
      split at ok
      · rename_i valid
        have same := valid.1
        rw [paid ok]
        simp only [FarmCalls.resize]
        rw [FarmCalls.located hit,same]
        exact update _ _ _ _ _ (by intro eq; apply other; rw [action,eq]; rfl)
      contradiction

def Named (d : Policy n) (c : Manager n) (start : Snapshot n) (xs : List (Step p n))
    (key : String) (owner : Fin n) : Prop :=
  ∃ l x b s t a method action q req,
    xs = l ++ .invoke x :: b ∧ FarmPosted.At c start s (ledger start.ledger l) ∧
    read s.positions key = read start.positions key ∧ read s.positions key ≠ read t.positions key ∧
    FarmPosted.Applied d c s x t a method owner action q ∧
    (let request : Request n := ⟨c.now a.ticket,owner,x.inv.auth,action⟩
     FarmProgram.invoke c.venue s request =
       .accepted t (FarmRefinement.value c.venue s request)) ∧
    FarmPrecision.Covered c.venue c.origin t ∧ FarmTicket.position action = some key ∧
    d.resolve.account (d.users a.ticket.key).account = some owner ∧
    x.tag = some (a.ticket.key,req) ∧
    FarmTicket.decode d a.ticket.key req.val.body = some (owner,method,action) ∧
    (SignedBudget.Alternative (MultiSigner.signer d.users a.ticket.key)
      (MultiSigner.project a.ticket.key l) req ∨
     FarmTicket.Released d l a.ticket.key req owner method action)

theorem changed (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (owned : address start.positions key = some (owner,slot))
    (different : read start.positions key ≠ read z.positions key) :
    Named d c start xs key owner := by
  obtain ⟨l,x,b,u,w,out,split,prior,same,change,_,ran,one,_⟩ :=
    PostedChange.witness (fun state => read state.positions key) ok different
  obtain ⟨s,rfl,opening,before⟩ := FarmPosted.linked prior
  obtain ⟨ready,keep⟩ := before.preserved initial
  rw [← opening] at ran
  obtain ⟨t,a,m,actor,i,q,req,rfl,_,app,tag,_,decoded⟩ := FarmTicket.dispatched ran one
  have targeted : FarmTicket.position i = some key := by
    apply Classical.byContradiction
    intro other
    apply change
    exact frame (s := s) (t := t) (r := ⟨c.now a.ticket,actor,x.inv.auth,i⟩) app.executed other
  obtain ⟨j,registered⟩ := (FarmTicket.exactPayment app ready).2 key targeted
  have old := (app.preserved ready).2 _ _ (keep _ _ owned)
  rw [old] at registered
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj registered)
  have authority := app.authority
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  rw [issued.valid.authority] at authority
  obtain ⟨invoked,covered⟩ := FarmRefinement.applied ready app
  exact ⟨l,x,b,s,t,a,m,i,q,req,split,⟨ready,keep,opening⟩,same,change,app,invoked,covered,
    targeted,authority,tag,decoded,FarmTicket.origin timed (codec _) split tag decoded⟩

theorem quiet (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (owned : address start.positions key = some (owner,slot))
    (silent : ∀ l x b, xs = l ++ .invoke x :: b →
      ∀ k, d.resolve.account (d.users k).account = some owner →
        .exposeKey k ∉ MultiSigner.events l ∧ ∀ e, .send k e ∉ MultiSigner.events l) :
    read start.positions key = read z.positions key := by
  apply Classical.byContradiction
  intro different
  obtain ⟨l,x,b,s,t,a,m,i,q,req,split,_,_,_,_,_,_,_,account,_,_,origin⟩ :=
    changed initial ok timed codec owned different
  obtain ⟨hidden,unsent⟩ := silent l x b split a.ticket.key account
  rcases origin with ⟨before,e,after,sig,whereAt,_,why,_⟩ | ⟨_,_,sent,_⟩
  · rw [MultiSigner.observations] at whereAt
    have member : e ∈ MultiSigner.events l := by rw [whereAt]; simp
    rcases why with rfl | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact hidden member
    · exact unsent _ member
    · exact unsent _ member
  exact unsent _ sent

end SoraSwap.FarmRecord

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SalePosted
import SoraSwap.CodeC10GuestLedger

/-! Check a single posted creation against the sale state and the
registration domains observed at the service boundary. A registration
operation in the principal ledger alone carries no domain. -/
namespace SoraSwap.CodeC10Sale
open PostedHistory (Policy Batch batch lookup)
open SalePosted (Manager State Route Ready Applied)
open SaleIssuance (Terms)
open SaleIssuance.Projection (issue)
open CodeC10GuestLedger (Exact total)

variable {n : Nat}

/-- Require exactly one committed call. A malformed registration or a
domain from a different approval cannot pass this check. -/
def review (d : Policy n) (c : Manager n) (s : State n) (calls : List (Batch n))
    (homes : List String) : Option (State n) := do
  let [b] := calls | none
  let a ← lookup d b
  let domain ← a.ticket.args.lookup "owning_domain"
  if b.name = Route.create.name ∧ homes = [domain] then SalePosted.step d c s b
  else none

variable {d : Policy n} {c : Manager n} {s z : State n} {x : MultiSigner.Call n}
  {a : AssetPermit.Approval n} {homes : List String} {id : Nat} {actor : Fin n}

theorem submitted (chosen : lookup d (batch x) = some a)
    (ok : review d c s [batch x] homes = some z) :
    ∃ actor id, Applied d c s x z a .create actor (.create id) ∧ homes = [c.domain id] := by
  simp only [review,chosen,Option.bind_eq_bind,Option.bind_some] at ok
  obtain ⟨home,field,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · rename_i guard
    obtain ⟨b,r,signer,i,run⟩ := SalePosted.applied rest
    have same := Option.some.inj (chosen.symm.trans (PostedHistory.lookup_iff.mpr run.approved))
    subst b
    have entry : r.name = Route.create.name := run.entry.symm.trans guard.1
    have route : r = .create := by
      have eq := congrArg SalePosted.route entry
      rwa [SalePosted.named,SalePosted.named,Option.some.injEq] at eq
    subst r
    have fields := run.fields
    cases i <;> try contradiction
    case create key =>
      refine ⟨signer,key,run,?_⟩
      have eq := Option.some.inj (field.symm.trans fields.2.1)
      rw [guard.2,eq]
  · contradiction

def remainder (u : Terms n) := u.supply - u.claims - u.seed

/-- The principal ledger, before accounting for auxiliary native charges. -/
structure Issued (u : Terms n) (l t : Ledger.State n) : Prop where
  fresh : l.policy u.token = .absent ∧ l.supply u.token = 0 ∧ ∀ i, l.balance u.token i = 0
  valid : 0 < u.supply ∧ u.claims + u.seed ≤ u.supply ∧ u.treasury ≠ u.factory
  supply : t.supply u.token = u.supply
  held : t.balance u.token u.factory = u.claims + u.seed
  paid : t.balance u.token u.treasury = remainder u
  closed : t.policy u.token = .closed
  other : ∀ i, i ≠ u.factory → i ≠ u.treasury → t.balance u.token i = 0
  frame : ∀ coin, coin ≠ u.token → t.balance coin = l.balance coin ∧
    t.supply coin = l.supply coin ∧ t.policy coin = l.policy coin
  backed : Ledger.Backed t
  later : ∀ auth ops, (Ledger.commit auth t ops).policy u.token = .closed ∧
    (Ledger.commit auth t ops).supply u.token ≤ u.supply

theorem allocation {u : Terms n} {l : Ledger.State n} {v : SaleIssuance.State n}
    {st : SaleIssuance.Status n} {auth : Ledger.Admit n}
    (back : Ledger.Backed l) (ok : SaleIssuance.Projection.create u st auth l = some v) :
    Issued u l v.ledger := by
  obtain ⟨guards,ran,book,size⟩ := SaleIssuance.accepted ok
  obtain ⟨_,_,ne,supply,held,paid,closed⟩ := SaleIssuance.issuance ok back
  have empty := SaleIssuance.empty_balance ok back
  have eq := CodeC10GuestLedger.exact ran
  rw [size] at supply
  rw [book] at held
  simp only [SaleIssuance.Projection.approved,decide_eq_true_eq] at guards
  refine ⟨?_,⟨guards.2.1,guards.2.2.1,ne⟩,supply,held,paid,closed,?_,?_,eq.backing back,
    SaleIssuance.no_reissuance ok back⟩
  · simp only [issue,List.cons_append,Ledger.run] at ran
    obtain ⟨_,reg,_⟩ := Option.bind_eq_some_iff.mp ran
    simp [Ledger.step,Ledger.allowed] at reg
    exact ⟨reg.1.2.1,reg.1.2.2,empty⟩
  · intro i left right
    have wallet := eq.accounts u.token i
    by_cases send : remainder u > 0 <;> unfold remainder at send <;>
      simpa [issue,send,total,Ledger.debit,Ledger.credit,left,right,empty] using wallet
  · intro coin different
    have rows := eq.accounts coin
    have size := eq.assets coin
    have state := eq.policies coin
    by_cases send : remainder u > 0 <;> unfold remainder at send <;>
      simp [issue,send,total,CodeC10GuestLedger.policy,Ne.symm different] at rows size state <;>
      exact ⟨funext rows,size,state⟩

theorem created (init : Ready c s) (app : Applied d c s x z a .create actor (.create id)) :
    let u := c.factory.terms id
    actor = c.owner ∧ u.factory = c.factory.account ∧ x.inv.ops = issue u ∧
    Issued u s.ledger z.ledger ∧ Ready c z := by
  have ready := app.effect.preserved init
  have effect := app.effect
  generalize eq : x.inv.ops = os at effect ⊢
  cases effect with
  | create _ who factory _ ok =>
    exact ⟨who,factory,rfl,allocation init.pool.backed ok,ready⟩

open CodeC10Exposure (Run Checked ops domains Literals)
open CodePublicFrame (Names)
open CodeC10Events (observed)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open MultiSigner (ledger)
open AssetNumber (magnitude)

def packets (names : Names n) (lit : Literals) (home : String) (u : Terms n) :
    List (AssetAccess.Op × Option (CodeC10Launch.Packet String)) :=
  let token := names.asset u.token
  let factory := names.account u.factory
  let mint := [factory,token,magnitude u.supply]
  let send := [factory,names.account u.treasury,token,magnitude (remainder u),lit.scope]
  [(.register,some ([token,home],[token,lit.sale,lit.spec,lit.once,home])),
   (.mint,some (mint,mint))] ++
   if remainder u > 0 then [(.transfer,some (send,send))] else []

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
  {names : Names n} {lit : Literals} {α : Type} {r : Run n α}

theorem projection (u : Terms n) (home : String) (names : Names n) (lit : Literals) :
    CodeC10Privacy.projected names (issue u)
      (CodeC10Exposure.rebuild lit ((issue u).map fun o => AssetTrace.kind o.action) [home]) =
    packets names lit home u := by
  simp only [packets,remainder,issue]
  split <;> simp [CodeC10Privacy.projected,CodeC10Exposure.rebuild,CodePublicFrame.render,
    AssetTrace.kind,CodeC10Events.expand,CodeC10Events.publish] <;> omega

def check (c : Manager n) (s : State n) (r : Run n α) :=
  review r.d c s (PostedHistory.posted r.s r.xs) (domains r.calls)

structure Result (c : Manager n) (s z : State n) (r : Run n α)
    (names : Names n) (lit : Literals) (x : MultiSigner.Call n)
    (a : AssetPermit.Approval n) (id : Nat) : Prop where
  sale : Applied r.d c s x z a .create c.owner (.create id)
  sameFactory : (c.factory.terms id).factory = c.factory.account
  home : domains r.calls = [c.domain id]
  booked : ops r = issue (c.factory.terms id)
  packets : r.calls.map observed = CodeC10Sale.packets names lit (c.domain id) (c.factory.terms id)
  after : ledger r.s r.xs = z.ledger
  allocation : Issued (c.factory.terms id) r.s (ledger r.s r.xs)
  ready : Ready c z

theorem result (code : CodeC10Coverage.Verified files bundle table)
    (audit : Checked files bundle names lit r)
    (one : PostedHistory.posted r.s r.xs = [batch x])
    (approved : lookup r.d (batch x) = some a) (orders : ops r = x.inv.ops)
    (init : Ready c s) (starts : r.s = s.ledger) (pass : check c s r = some z) :
    ∃ id, Result c s z r names lit x a id := by
  rw [check,one] at pass
  obtain ⟨signer,key,applied,home⟩ := submitted approved pass
  obtain ⟨owner,vault,os,balances,next⟩ := created init applied
  subst signer
  have rows := orders.trans os
  have same : ledger r.s r.xs = z.ledger := by
    have seen : CodePublicLog.replay r.s (ops r) = some (ledger r.s r.xs) :=
      CodePublicLog.posted _ _
    rw [starts,orders] at seen
    rw [starts]
    exact Option.some.inj (seen.symm.trans (applied.effect.ledger init))
  refine ⟨key,applied,vault,home,rows,?_,same,?_,next⟩
  · rw [← CodeC10Exposure.predict code audit,rows,home,projection]
  · rw [same,starts]
    exact balances

theorem independent {β : Type} {t : Run n β} {s' z' : State n}
    {y : MultiSigner.Call n} {b : AssetPermit.Approval n}
    (left : Result c s z r names lit x a id)
    (right : Result c s' z' t names lit y b id) :
    r.calls.map observed = t.calls.map observed :=
  left.packets.trans right.packets.symm


end SoraSwap.CodeC10Sale

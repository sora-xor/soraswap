/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceBatch
import SoraSwap.EdHistory

/-!
A paid tick gets its own pre-call hook and pool state. The independent
quote uses only that state, the time and the signed ticket. Check that
the same state passes the product step. A complete hook interval can
supply the states in the exact order reached by the chronological scan.
-/
namespace SoraSwap.HookEvidence
open SourceBatch (Tick tickPlan)
open AssetIntent (Ticket)
open TwammIndexed (Manager State)
open PostedHistory (Policy Batch lookup batch posted scan Approved)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {u v z : State c}
  {x : Call n} {b : Batch n} {ticks : Ticket → Option (Tick n)} {a : AssetPermit.Approval n}
  {s : Ledger.State n} {xs l r : List (Step p n)}

def check (d : Policy n) (ticks : Ticket → Option (Tick n)) (b : Batch n) : Bool :=
  if b.name = AmountRoute.root then
    (lookup d b).any fun a => (ticks a.ticket).any fun snap =>
      (TwammPosted.step d snap.manager snap.state b).isSome
  else true

theorem applied (ok : TwammPosted.step d c u (batch x) = some v)
    (approved : Approved d (batch x) a) (atState : ticks a.ticket = some ⟨c,u⟩)
    (tick : a.ticket.signature.root = AmountRoute.root) :
    tickPlan ticks a.ticket = some x.inv.ops := by
  obtain ⟨other,r,actor,i,app⟩ := TwammPosted.applied ok
  have same := Option.some.inj ((PostedHistory.lookup_iff.mpr approved).symm.trans
    (PostedHistory.lookup_iff.mpr app.approved))
  subst other
  obtain ⟨_,_,_,name,issued⟩ := approved
  have active : r.name = TwammPosted.Route.tick.name := app.entry.symm.trans (name.symm.trans tick)
  have rt : r = .tick := by
    cases r <;> first | rfl | contradiction
  subst r
  have action : i = .tick := by
    have fields := app.fields
    cases i <;> first | rfl | contradiction
  subst i
  have addr := Option.some.inj (issued.valid.address.symm.trans app.address)
  have enabled := app.granted.resolve_left (by decide)
  have effect := app.effect
  cases effect with
  | tick due prepared ordered run =>
    simp only [tickPlan,atState,Option.bind_eq_bind,Option.bind_some,addr,enabled,app.time,
      and_self,ite_true,prepared,ordered]

theorem predicted (ok : check d ticks (batch x) = true)
    (approved : Approved d (batch x) a) (tick : a.ticket.signature.root = AmountRoute.root) :
    tickPlan ticks a.ticket = some x.inv.ops := by
  have queried := PostedHistory.lookup_iff.mpr approved
  have name : (batch x).name = AmountRoute.root := by
    obtain ⟨_,_,_,root,_⟩ := approved
    exact root.symm.trans tick
  simp only [check,name,ite_true,queried,Option.any_some,Option.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨c,u⟩,atState,v,step⟩ := ok
  exact applied step approved atState tick

theorem checked (step : TwammPosted.step d c u b = some v)
    (capture : ∀ a, lookup d b = some a → b.name = AmountRoute.root →
      ticks a.ticket = some ⟨c,u⟩) : check d ticks b = true := by
  obtain ⟨a,hit,_⟩ := Option.bind_eq_some_iff.mp step
  unfold check
  split
  · rename_i name
    simp only [hit,Option.any_some,capture a hit name,step,Option.isSome_some]
  rfl

def Captured (d : Policy n) (ticks : Ticket → Option (Tick n)) (u : State c)
    (xs : List (Step p n)) :=
  ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger u.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    (batch x).name = AmountRoute.root →
    ∀ prior a, scan (TwammPosted.step d c) u (posted u.ledger l) = some prior →
      lookup d (batch x) = some a → ticks a.ticket = some ⟨c,prior⟩

theorem replay (ok : scan (TwammPosted.step d c) u (posted u.ledger xs) = some z)
    (capture : Captured d ticks u xs) :
    (posted u.ledger xs).all (check d ticks) = true := by
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨l,x,r,t,split,rfl,ran,active⟩ := EdHistory.occurrence mem
  obtain ⟨before,after,first,one,_⟩ := PostedHistory.atCall ok split ran active
  exact checked one (fun a hit name => capture l x r t split ran active name before a first hit)

theorem initialSegment (ok : (posted s (l ++ r)).all (check d ticks) = true) :
    (posted s l).all (check d ticks) = true := by
  rw [PostedHistory.append,List.all_append,Bool.and_eq_true] at ok
  exact ok.1

end SoraSwap.HookEvidence

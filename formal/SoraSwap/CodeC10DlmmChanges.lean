/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmSequence
import SoraSwap.DlmmEdit

/-! Retrieve the physical accounting and the position witness together
for any accepted edit, using the signed request to select its bin. -/
namespace SoraSwap.CodeC10DlmmChanges
open CodeC10DlmmSequence (Entry Bundle)
open CodeC10DlmmHolding (Tied request)
open CodeC10DlmmBook (Stored)
open CodeC10DlmmWitness (Frame)
open DlmmCustody (view)
open LiquidityPosted (Manager State Pick Change)
open DlmmReturn (Notice)

theorem liquidity {n : Nat} {names : CodeC10DlmmLayout.Names} {c : Manager n}
    {s t : State n} {db : StatePoint.Store} {f : Frame} {b : Bundle} {k : StateCell.Codec}
    {o : DlmmVerify.Observation n} {x : MultiSigner.Call n} {r : Notice n}
    {raw : String} {action : Change}
    (a : Entry names c s t db f b k o x r) (hit : request c r = some (raw,action)) :
    ∃ pos : Pick c s r.actor raw action, ∃ pair, f.2 = some pair ∧
      Tied k o.policy t pos db f.1 pair ∧ DlmmEdit.Changes pos t ∧
      DlmmReturn.Receipt pos t x.inv.ops r.result ∧
      Stored k c.pool.poolAddress db pos.key (view s pos.key) ∧
      Stored k c.pool.poolAddress f.1 pos.key (view t pos.key) := by
  rcases a.position with ⟨_,no,_⟩ | ⟨_,_,pos,pair,req,present,_,effect,receipt,tied⟩
  · rw [hit] at no
    contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans req))
  have old : pos.key ∈ s.market.keys := pos.row.key
  have new : pos.key ∈ t.market.keys := by
    rw [(LiquidityHistory.preserved a.paid.after.2).keys,
      ← (LiquidityHistory.preserved a.paid.prior.2).keys]
    exact old
  exact ⟨pos,pair,present,tied,DlmmEdit.changes a.paid.prior effect,receipt,
    a.before.1.each _ old,a.after.1.each _ new⟩

open LiquidityHistory (lookup)
open CodeC10DlmmSlot (decode)
open DlmmPosition (values)

variable {n : Nat} {names : CodeC10DlmmLayout.Names} {c : Manager n}
    {s t : State n} {db : StatePoint.Store} {f : Frame} {b : Bundle} {k : StateCell.Codec}
    {o : DlmmVerify.Observation n} {x : MultiSigner.Call n} {r : Notice n}
    {bin : Int} {i : Nat}

/-- A swap edits no position. A liquidity action edits just the signed name. -/
theorem unaffected (a : Entry names c s t db f b k o x r)
    (other : ∀ raw action, request c r = some (raw,action) → c.name bin i ≠ raw)
    (side : Bool) : lookup t.now bin side i = lookup s.now bin side i := by
  rcases a.position with ⟨_,_,u,v,w,y,terms⟩ | ⟨raw,action,pos,_,req,_,_,effect,_⟩
  · have same := ((a.swaps u v w y terms).2.2.1 bin side).2
    rw [lookup,lookup,same]
  · have changes := DlmmEdit.changes a.paid.prior effect
    by_cases key : bin = pos.key
    · subst bin
      exact changes.positions i (fun eq => other raw action req
        (by rw [eq,c.inverse _ _ _ pos.located])) side
    · rw [lookup,lookup,changes.inventory bin key]

/-- Both committed projections agree on every other position's bin,
shares, debts, credits and resolved owner. This allows owner aliases. -/
theorem preserved (a : Entry names c s t db f b k o x r)
    (hit : (bin,i) ∈ DlmmSlots.indices s)
    (other : ∀ raw action, request c r = some (raw,action) → c.name bin i ≠ raw) :
    ∃ p ∈ b.earlier, ∃ q ∈ b.later, p.path = q.path ∧
    ∃ before after left right,
      o.policy.resolve.account before = some (c.cfg.owner bin i) ∧
      o.policy.resolve.account after = some (c.cfg.owner bin i) ∧
      decode k (StatePoint.read db p.path) = some (some (values before bin left right)) ∧
      decode k (StatePoint.read f.1 q.path) = some (some (values after bin left right)) := by
  obtain ⟨key,pos,prior⟩ := (DlmmSlots.mem a.paid.prior true).mp hit
  have live : bin ∈ t.market.keys := by
    rw [(LiquidityHistory.preserved a.paid.after.2).keys,
      ← (LiquidityHistory.preserved a.paid.prior.2).keys]
    exact key
  have next := (unaffected a other true).trans prior
  obtain ⟨p,first,_,path,_,old,left,right,data,owner,l,r₁,_,read,_,parsed⟩ :=
    a.before.2.1.covered bin key true i pos prior
  obtain ⟨q,last,_,location,_,new,left',right',data',who,l',r₂,_,read',_,parsed'⟩ :=
    a.after.2.1.covered bin live true i pos next
  rw [unaffected a other true,l] at l'
  rw [unaffected a other false,r₁] at r₂
  cases Option.some.inj l'
  cases Option.some.inj r₂
  exact ⟨p,first,q,last,Option.some.inj (path.symm.trans location),old,new,left,right,owner,who,
    by rw [read,parsed],by rw [read',parsed']⟩

end SoraSwap.CodeC10DlmmChanges

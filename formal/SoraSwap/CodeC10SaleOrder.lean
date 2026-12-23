/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Sale
import SoraSwap.CodeC10HostPrivacy

/-! Specialize the retained host suffix to exact typed instructions.
Keep each authority stamp, including the optional third stamp. -/
namespace SoraSwap.CodeC10SaleOrder
open CodeC10HostQueue (Stamp Effect Input)
open CodeC10HostPrivacy (describe stamps)
open CodeC10Sale (Result remainder)
open CodeC10Exposure (Run Checked Literals ops domains)
open SaleIssuance (Terms)
open SaleIssuance.Projection (issue)
open CodeC10HostFrame (Word)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open SalePosted (Manager State)

variable {n : Nat}

inductive Order (home : String) (u : Terms n) : List (Effect n) → Prop
  | kept (a b : Stamp) (zero : remainder u = 0) :
    Order home u [⟨a,.register u.token home⟩,⟨b,.mint u.token u.factory u.supply⟩]
  | sent (a b g : Stamp) (positive : remainder u > 0) :
    Order home u [⟨a,.register u.token home⟩,⟨b,.mint u.token u.factory u.supply⟩,
      ⟨g,.move u.token u.factory u.treasury (remainder u) .global⟩]

theorem exactRows (u : Terms n) (home : String) (tags : List Stamp)
    (count : tags.length = (issue u).length) :
    Order home u (describe tags (issue u) [home]) := by
  simp only [issue] at count ⊢
  split at count
  · rename_i send
    rw [ite_eq_left send]
    rcases tags with _|⟨a,_|⟨b,_|⟨g,_|_⟩⟩⟩ <;> simp at count
    exact .sent a b g send
  · rename_i keep
    rw [ite_eq_right keep]
    rcases tags with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp at count
    exact .kept a b (by unfold remainder; omega)

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word}
  {c : Manager n} {s z : State n} {id : Nat} {x : MultiSigner.Call n}
  {a : AssetPermit.Approval n} {xs : List (Input n)}

theorem ordered (code : CodeC10Coverage.Verified files bundle table)
    (audit : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (sale : Result c s z r names lit x a id) :
    Order (c.domain id) (c.factory.terms id) (describe (stamps xs) (ops r) (domains r.calls)) := by
  have size := congrArg List.length
    (CodeC10Exposure.tags (CodeC10HostAudit.recording code audit events))
  rw [sale.booked,sale.home]
  apply exactRows
  simpa only [stamps,List.length_map,sale.booked] using size

end SoraSwap.CodeC10SaleOrder

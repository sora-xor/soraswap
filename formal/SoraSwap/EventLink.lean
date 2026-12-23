/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventInclusion

/-! Bind each operation of each approved call to its exact consecutive
group of originals in block order. The matching is positional. Native
asset events carry no transaction identifier. -/
namespace SoraSwap.EventLink
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open EventCoverage (Authority Evidence Verified)
open EventProjection (Indexed Item)
open EventJournal (Realized atPositions)
open AssetEmission (Rules group presence eligible next)
open EventIdentity (Index)
open AssetAccess (Entry)
open MultiSigner (Directory Step Call ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State Op)
open EffectAudit (Permits batches expected)

def Recorded (actual : List Bytes) (i : Nat) (items : List (Item Nat)) :=
  ∀ (j : Nat) y, items[j]? = some y →
    ∃ x : Item Bytes, actual[i+j]? = some (EventWire.encode x) ∧
      EventWire.decode (EventWire.encode x) = .asset x ∧
      y.domain = x.domain ∧ EventProjection.read x.effect = some y.effect

theorem atIndex {ys : List (Item Nat)} {i j : Nat} {y : Item Nat}
    (hit : ys[j]? = some y) : Indexed.mk (i+j) y ∈ atPositions i ys := by
  induction ys generalizing i j with
  | nil => simp at hit
  | cons head tail ih =>
    cases j with
    | zero =>
      cases Option.some.inj hit
      exact List.mem_cons_self
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact List.mem_cons_of_mem _ (ih hit)

theorem original {actual : List Bytes} {i : Nat} {items : List (Item Nat)}
    {before after : List Indexed}
    (ok : EventProjection.project EventWire.decode 0 actual =
      some (before ++ atPositions i items ++ after)) : Recorded actual i items := by
  intro j y hit
  have seen := List.mem_append_left after (List.mem_append_right before (atIndex (i := i) hit))
  obtain ⟨raw,x,index,parsed,domain,fields⟩ :=
    (EventProjection.position ok (i+j) y).mp (by simpa using seen)
  rw [(EventWire.selected parsed).1] at index parsed
  exact ⟨x,index,parsed,domain,fields⟩

variable {n : Nat} {pop : Population} {auth : Authority} {strict : Bool} {pin : Pin}
  {entries : List Entry} {users : Directory} {r : Rules n} {d : Index n}
  {derive : CredentialBinding.Derive} {s t : State n} {xs l tail : List (Step pop n)}
  {allow : Permits n} {e : Evidence} {u v : World} {actual : List Bytes}
  {x : Call n} {o : Op n} {left right : List (Op n)}

def label (x : Call n) (ops : List (Op n)) := ops.map (x.inv.entry, ·)

theorem portion (ok : EffectAudit.Verified entries users s xs allow)
    (split : xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (atOp : x.inv.ops = left ++ o :: right) :
    expected allow (batches s (inputs xs)) =
      (expected allow (batches s (inputs l)) ++ label x left) ++
      (x.inv.entry,o) :: (label x right ++ expected allow (batches t (inputs tail))) := by
  have active : x.inv.ops ≠ [] := by simp [atOp]
  obtain ⟨k,req,tag,issued,_⟩ := ok.origin _ _ _ _ split ran active
  rw [split,EffectAudit.append]
  change expected allow (batches s (inputs l) ++
    batches (ledger s l) (.invoke x :: inputs tail)) = _
  simp [batches,ran,active,expected,tag,issued,label]
  simp [atOp]

theorem signed (pass : Verified auth strict pin entries users r d derive s xs allow e u v actual)
    (split : xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (atOp : x.inv.ops = left ++ o :: right) :
    let start := expected allow (batches s (inputs l)) ++ label x left
    let finish := label x right ++ expected allow (batches t (inputs tail))
    KeyedJournal.Posted (e.transactions.source auth.toAuthority) pin e.cut e.transactions.records
      derive s l x allow ∧
    ∃ a m z i before after,
      Realized r e.tables s (presence e.tables.initial) start before a m ∧
      eligible r e.tables o = true ∧ Ledger.step (fun _ _ => true) a o = some z ∧
      Recorded actual i (group r m a z o) ∧
      EventProjection.project EventWire.decode 0 actual =
        some (before ++ atPositions i (group r m a z o) ++ after) ∧
      Realized r e.tables z (next r m z o) finish after (ledger s xs) (presence e.tables.final) := by
  obtain ⟨rows,seen⟩ := pass.observed
  have real := seen.journal
  rw [portion pass.signed split ran atOp] at real
  obtain ⟨before,after,a,m,z,i,parts,prior,valid,paid,final⟩ := EventJournal.split real
  have position := seen.original.trans (congrArg some parts)
  exact ⟨pass.confirmed _ _ _ _ split ran (by simp [atOp]),a,m,z,i,before,after,
    prior,valid,paid,original position,position,final⟩

end SoraSwap.EventLink

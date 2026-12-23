/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmSlot
import SoraSwap.DlmmPosition
import SoraSwap.DlmmRules

/-! Check the two committed position records for the signed edit.
The proof paths and the model slot must come from the very same name. -/
namespace SoraSwap.CodeC10DlmmHolding
open LiquidityPosted (Manager State Change Pick)
open DlmmPayment (Paid)
open DlmmReturn (Notice)
open StateCell (Codec)
open StatePoint (Proof Store commitment)
open StateRoot (Word)
open AssetValues (Value)
open CodeC10DlmmSlot (load key decode Trusted)
open MultiSigner (Call)
open PostedHistory (Policy)

structure Pair where
  prior : Proof
  after : Proof

def Trust (s z : Store) : Option Pair → Prop
  | none => True
  | some p => Trusted s p.prior ∧ Trusted z p.after

variable {n : Nat} {c : Manager n} {s z : State n} {r : Notice n}
  {codec : Codec} {d : Policy n} {x : Call n} {u v : Store} {p : Pair}
  {e : Option Pair} {raw : String} {action : Change} {who : Fin n}

def request (c : Manager n) (r : Notice n) := do
  let route ← LiquidityPosted.route r.ticket.signature.root
  LiquidityPosted.read c r.ticket route

def compare (codec : Codec) (d : Policy n) (c : Manager n) (s z : State n)
    (raw : String) (left right : Word) (p : Pair) : Bool :=
  (load codec c.pool.poolAddress raw left p.prior).any fun before =>
    (load codec c.pool.poolAddress raw right p.after).any fun after =>
      after.isSome && DlmmPosition.check d.resolve.account c s raw before &&
        DlmmPosition.check d.resolve.account c z raw after

def check (codec : Codec) (d : Policy n) (c : Manager n) (s z : State n)
    (r : Notice n) (left right : Word) (e : Option Pair) :=
  match request c r, e with
  | some (raw,_), some p => compare codec d c s z raw left right p
  | none, none => true
  | _, _ => false

def Row (codec : Codec) (db : Store) (addr raw : String) (pr : Proof)
    (record : Option (List Value)) :=
  key codec addr raw = some pr.path ∧
  pr.answer.result = StatePoint.read db pr.path ∧
  decode codec (StatePoint.read db pr.path) = some record ∧
  load codec addr raw (commitment db) pr = some record

def Prior (d : Policy n) (pos : Pick c s who raw action) : Option (List Value) → Prop
  | none => action.creates = true ∧ pos.slot = (s.now.inventory pos.key true).positions.length ∧
      pos.state = LiquidityHistory.fresh s.now pos.key
  | some xs => pos.state = s.now ∧ pos.base.current.shares = pos.quote.current.shares ∧
      ∃ literal, d.resolve.account literal = some who ∧
        xs = DlmmPosition.values literal pos.key pos.base.current pos.quote.current

def Tied (codec : Codec) (d : Policy n) (z : State n) (pos : Pick c s who raw action)
    (u v : Store) (p : Pair) :=
  p.prior.path = p.after.path ∧
  ∃ before after, Row codec u c.pool.poolAddress raw p.prior before ∧
    Row codec v c.pool.poolAddress raw p.after (some after) ∧
    (before = none ↔ StatePoint.read u p.prior.path = none) ∧ Prior d pos before ∧
    DlmmPosition.Aligned d.resolve.account c s raw before ∧
    ∃ b q a, LiquidityHistory.lookup z.now pos.key true pos.slot = some b ∧
      LiquidityHistory.lookup z.now pos.key false pos.slot = some q ∧
      d.resolve.account a = some who ∧ b.shares = q.shares ∧
      after = DlmmPosition.values a pos.key b q

theorem tied (pos : Pick c s who raw action)
    (trust : Trust u v (some p))
    (ok : compare codec d c s z raw (commitment u) (commitment v) p = true) :
    Tied codec d z pos u v p := by
  simp only [compare,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨before,first,after,last,⟨yes,prior⟩,next⟩ := ok
  obtain ⟨after,rfl⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨a1,a2,a3⟩ := CodeC10DlmmSlot.bound trust.1 first
  obtain ⟨b1,b2,b3⟩ := CodeC10DlmmSlot.bound trust.2 last
  refine ⟨Option.some.inj (a1.symm.trans b1),before,after,⟨a1,a2,a3,first⟩,
    ⟨b1,b2,b3,last⟩,CodeC10DlmmSlot.absent trust.1 first,?_,DlmmPosition.checked.mp prior,?_⟩
  · cases before with
    | none => exact DlmmPosition.fresh pos prior
    | some => exact DlmmPosition.selected pos prior
  · obtain ⟨_,_,whereAt,_,_,b,q,a,left,right,owner,shares,eq⟩ := DlmmPosition.present.mp next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pos.located.symm.trans whereAt))
    exact ⟨b,q,a,left,right,owner.trans (congrArg some pos.owner),shares,eq⟩

def Linked (codec : Codec) (d : Policy n) (c : Manager n) (s z : State n)
    (x : Call n) (r : Notice n) (u v : Store) (e : Option Pair) :=
  (e = none ∧ request c r = none ∧ ∃ side amount minimum full,
    r.terms = .swap side amount minimum full) ∨
  ∃ raw action, ∃ pos : Pick c s r.actor raw action, ∃ p, request c r = some (raw,action) ∧
    e = some p ∧ r.terms = DlmmTerms.edit action ∧ LiquidityPosted.Effect pos x.inv.ops z ∧
    DlmmReturn.Receipt pos z x.inv.ops r.result ∧ Tied codec d z pos u v p

theorem linked (paid : Paid d c s z x r) (trust : Trust u v e)
    (ok : check codec d c s z r (commitment u) (commitment v) e = true) :
    Linked codec d c s z x r u v e := by
  cases paid.basis with
  | @edit _ a route actor name kind result pos order calculated =>
    obtain ⟨_,_,_,root,_⟩ := order.approved
    have req : request c ⟨a.ticket,actor,DlmmTerms.edit kind,result⟩ = some (name,kind) := by
      simp [request,root.trans order.entry,LiquidityPosted.named,order.parsed]
    unfold check at ok
    rw [req] at ok
    cases e with
    | none => contradiction
    | some pair =>
      exact .inr ⟨name,kind,pos,pair,req,rfl,rfl,order.effect,calculated,tied pos trust ok⟩
  | @swap _ a route quote _ _ price =>
    have miss : LiquidityPosted.route a.ticket.signature.root = none := by
      rw [price.entry.trans price.name]
      cases route <;> decide +kernel
    cases e with
    | none =>
      refine .inl ⟨rfl,?_,_,_,_,_,rfl⟩
      simp [request,miss]
    | some pair => simp [check,request,miss] at ok

theorem required {left right : Word} (found : request c r = some (raw,action)) :
    check codec d c s z r left right none = false := by
  simp [check,found]

theorem unchangedPath (ok : compare codec d c s z raw (commitment u) (commitment v) p = true) :
    p.prior.path = p.after.path := by
  simp only [compare,Option.any_eq_true] at ok
  obtain ⟨_,a,_,b,_⟩ := ok
  exact Option.some.inj ((CodeC10DlmmSlot.accepted.mp a).1.symm.trans
    (CodeC10DlmmSlot.accepted.mp b).1)

end SoraSwap.CodeC10DlmmHolding

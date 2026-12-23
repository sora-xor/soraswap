/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeCoverage

/-! Every original comes from an approved instruction at an exact
position in its group. Conversely, every selected instruction emits the
full approved group, with one effect per leg and no extra effects. -/
namespace SoraSwap.PurposeLink
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open QuantityCoverage (Authority Evidence)
open QuantitySource (Entry)
open QuantityFact (Fact)
open MultiSigner (Step Directory Call ledger)
open SignerTimeline (Population)
open Ledger (State Op)
open AssetEmission (Rules)
open EventIdentity (Index)
open EffectAudit (Permits)
open PurposePlan (Policy)
open PurposeFrames (Instruction)
open PurposeCoverage (Verified Batch)
open PurposeEffect (extract decode)
open QuantityTape (Paid count)

variable {n : Nat} {pop : Population}

structure Movement (r : Rules n) (e : Evidence) (p : Policy) (y : Entry)
    (s t : State n) (o : Op n) (j : Nat) (raw : Fact Bytes) (f : Fact Nat) : Prop where
  original : Paid r.keys e.tokens p.authorities.plan y s t o j raw f
  position : PurposeGroup.At p.instructions j raw
  decoded : decode raw.definition (extract raw) = some (EventRecovery.move r.keys o)
  amount : KeyedQuantity.quantity (extract raw).amount = some f.amount ∧ 0 < f.amount
  canonical : ∀ bytes, KeyedQuantity.quantity bytes = some f.amount → bytes = (extract raw).amount

variable {auth : Authority} {pin : Pin} {entries : List AssetAccess.Entry} {users : Directory}
  {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive} {s t : State n}
  {xs l tail : List (Step pop n)} {allow : Permits n} {rules : PurposePlan.Rules}
  {e : Evidence} {u v : World} {actual : List Bytes} {x : Call n}
  {i j : Nat} {y : Entry} {p : Policy} {raw : Fact Bytes} {o : Op n} {f : Fact Nat}

theorem movement (checked : PurposeGroup.check p.instructions y.effects = true)
    (paid : Paid r.keys e.tokens p.authorities.plan y s t o j raw f) :
    Movement r e p y s t o j raw f := by
  obtain ⟨decoded,amount,pos,canonical⟩ := PurposeEffect.exact paid
  exact ⟨paid,PurposeGroup.original checked paid.effect,decoded,⟨amount,pos⟩,canonical⟩

theorem original (pass : Verified auth pin entries users r d derive s xs allow rules e u v actual)
    (atCall : e.source[i]? = some y) (hit : y.effects[j]? = some raw) :
    ∃ l x tail t p left o right a z f,
      xs = l ++ .invoke x :: tail ∧ Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧
      Batch auth pin r derive s l allow rules e i x y p ∧
      x.inv.ops = left ++ o :: right ∧ QuantityFact.monetary o = true ∧ count left = j ∧
      Ledger.run x.inv.auth (ledger s l) left = some a ∧ Ledger.step x.inv.auth a o = some z ∧
      Movement r e p y a z o j raw f := by
  obtain ⟨before,w,after,finish,policy,part,ran,_,batch⟩ := PurposeCoverage.recover pass atCall
  obtain ⟨left,op,right,a,z,f,ops,kind,pos,prior,step,paid⟩ := QuantityTape.covered batch.tape hit
  exact ⟨before,w,after,finish,policy,left,op,right,a,z,f,part,ran,batch,ops,kind,pos,prior,step,
    movement batch.purposes paid⟩

theorem position (batch : Batch auth pin r derive s l allow rules e i x y p)
    {left right : List (Op n)} (atOp : x.inv.ops = left ++ o :: right)
    (money : QuantityFact.monetary o = true) :
    ∃ a z raw f, Ledger.run x.inv.auth (ledger s l) left = some a ∧
      Ledger.step x.inv.auth a o = some z ∧ Movement r e p y a z o (count left) raw f := by
  have tape := batch.tape
  rw [atOp] at tape
  obtain ⟨a,z,prior,step,seen⟩ := QuantityTape.position tape
  rw [QuantityTape.Accounted,ite_eq_left money] at seen
  obtain ⟨effect,fact,paid⟩ := seen
  exact ⟨a,z,effect,fact,prior,step,movement batch.purposes paid⟩

theorem approved (batch : Batch auth pin r derive s l allow rules e i x y p)
    {before after : List Instruction} {ins : Instruction} {part : PurposeEffect.Part} {k : Nat}
    (split : p.instructions = before ++ ins :: after) (leg : (PurposeEffect.parts ins)[k]? = some part) :
    let pos := (PurposeGroup.rows before).length + k
    PurposeFrames.valid ins = true ∧
    ∃ raw left o right a z f, y.effects[pos]? = some raw ∧ extract raw = part ∧
      raw.grant = QuantityAuthority.grant (PurposeFrames.authorization ins) ∧
      x.inv.ops = left ++ o :: right ∧ count left = pos ∧
      Ledger.run x.inv.auth (ledger s l) left = some a ∧ Ledger.step x.inv.auth a o = some z ∧
      Movement r e p y a z o pos raw f := by
  obtain ⟨yes,effect,found,fields,grant⟩ := PurposeGroup.approved batch.purposes split leg
  obtain ⟨left,op,right,a,z,f,ops,_,pos,prior,step,paid⟩ := QuantityTape.covered batch.tape found
  exact ⟨yes,effect,left,op,right,a,z,f,found,fields,grant,ops,pos,prior,step,
    movement batch.purposes paid⟩

theorem unique (one : Batch auth pin r derive s l allow rules e i x y p)
    {other : Policy} {alt : PurposePlan.Rules}
    (two : Batch auth pin r derive s l allow alt e i x y other)
    (bind : PurposeSeparation.Binding p.instructions other.instructions) :
    p.instructions = other.instructions :=
  PurposeSeparation.unambiguous one.purposes two.purposes bind rfl

end SoraSwap.PurposeLink

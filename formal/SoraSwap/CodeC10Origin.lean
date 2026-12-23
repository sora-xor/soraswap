/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Selection
import SoraSwap.CodeC10Publish
import SoraSwap.CodeOrigin

/-! Match a direct write's expression vector to the actual C10 operand
setup, including literal names and KSV1 schemas. Keep incoming register
values and host reads abstract. -/
namespace SoraSwap.CodeC10Origin
open CodeCatalog (Card Place)
open CodeSelection (Expr Algebra symbolic eval)
open CodeC10Selection (prepare)
open CodeC10Literals (stateKey schema)
open CodeC10Image (File)
open CodePolicy (number)
open CodeOrigin (input semantic)

def Scalar (f : File) (name : String) (k s : Nat) :=
  stateKey f k name ∧
    ((((f.owner,name),AssetABI.Kind.account) ∈ AssetBindings.scalars) ∧ schema f s 7 ∨
     (((f.owner,name),AssetABI.Kind.asset) ∈ AssetBindings.scalars) ∧ schema f s 8)

instance (f : File) (name : String) (k s : Nat) : Decidable (Scalar f name k s) := by
  unfold Scalar; infer_instance

def named (f : File) (arg : String × Place) :=
  let key := (f.owner,arg.1)
  match arg.2 with
  | .state k s => decide (Scalar f arg.1 k s)
  | .authority => arg.1 == "context::authority()"
  | .subject => arg.1 == "context::seiyaku_subject()"
  | _ => arg.1 != "context::authority()" && arg.1 != "context::seiyaku_subject()" &&
    !(AssetBindings.scalars.any fun item => item.1 == key)

def stop (c : Card) := c.pc - CodeC10Publish.width (number c.op)
def start (c : Card) := stop c - c.count

def verify (f : File) (c : Card) :=
  f.owner == c.owner && c.args.all (named f) &&
    (prepare f symbolic (stop c) c.count).any fun r =>
      decide (CodePublish.inputs (number c.op) r = input c)

variable {α : Type} {c : Card} {f : File} {arg : String × Place}
  {k s : Nat} {r : Nat → Expr}

theorem state (ok : named f arg = true) (fromState : arg.2 = .state k s) :
    Scalar f arg.1 k s := by
  simpa [named,fromState] using ok

theorem authority (ok : named f arg = true) (h : arg.2 = .authority) :
    arg.1 = "context::authority()" := by
  simpa [named,h] using ok

theorem subject (ok : named f arg = true) (h : arg.2 = .subject) :
    arg.1 = "context::seiyaku_subject()" := by
  simpa [named,h] using ok

structure Selected (f : File) (c : Card) : Prop where
  owner : f.owner = c.owner
  names : ∀ pair ∈ c.args, named f pair = true
  operands : ∀ (α : Type) (a : Algebra α), ∃ b,
    prepare f a (stop c) c.count = some b ∧
    CodePublish.inputs (number c.op) b = (input c).map (eval a)

theorem selected (ok : verify f c = true) : Selected f c := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro β a
  cases h : prepare f symbolic (stop c) c.count with
  | none => simp [h] at ok
  | some b =>
    have same : CodePublish.inputs (number c.op) b = input c := by simpa [h] using ok.2
    exact ⟨_,CodeC10Selection.prepared a h,by rw [semantic,same]⟩


/-- Actual register contents and the publication log after both phases. -/
theorem delivered (choice : Selected f c)
    (packet : CodeC10Publish.Verified f c.pc (number c.op))
    (a : Algebra α) (p : CodePublish.Primitives α) :
    ∃ b t, prepare f a (stop c) c.count = some b ∧
      CodeC10Selection.Audited f a (stop c) c.count b ∧
      CodeC10Publish.run p b (CodeC10Publish.words f c.pc (number c.op)) = some t ∧
      t.log = (input c).map (eval a) ∧ CodeC10Publish.Delivered (number c.op) p b t := by
  obtain ⟨b,setup,operands⟩ := choice.operands _ a
  obtain ⟨t,ran,delivery⟩ := packet.execute _ p b
  exact ⟨b,t,setup,CodeC10Selection.audited setup,ran,delivery.order.trans operands,delivery⟩

end SoraSwap.CodeC10Origin

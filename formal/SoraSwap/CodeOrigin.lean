/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCatalog
import SoraSwap.CodeSelection

/-!
Connect symbolic operands with their direct source expressions. Storage
loads require the named source scalar, its exact type, the literal key and
the KSV1 schema. Authority and contract-subject reads are distinct sources.
-/
namespace SoraSwap.CodeOrigin
open CodeCatalog (Card Place)
open CodeSelection (Expr Algebra symbolic prepare eval)
open CodeBinding (Frame stateKey schemaTag size body)
open CodeImage (File)
open CodePolicy (number)

def term : Place → Expr
  | .reg i => .reg i
  | .stack n => .load .frame n
  | .load i n => .load (.reg i) n
  | .dereference i n => .load (.load .frame i) n
  | .state k s => .load (.unpack (.literal s) (.read (.literal k))) 8
  | .authority => .authority
  | .subject => .subject

def schema (f : File) (i code : Nat) :=
  Frame f i schemaTag 0 ∧ size f i = 56 ∧
    CodeHeader.part f.raw (body f i) 15 = 0x0500013156534b0000000000000008 ∧
    CodeHeader.part f.raw (body f i + 15) 1 = code

instance (f : File) (i code : Nat) : Decidable (schema f i code) := by
  unfold schema; infer_instance

def Scalar (f : File) (name : String) (k s : Nat) :=
  stateKey f k = some name ∧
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

def stop (c : Card) := c.pc - CodePublish.width (number c.op)
def start (c : Card) := stop c - c.count

def variables (c : Card) := c.args.map fun pair => term pair.2

def input (c : Card) :=
  if c.op = .transfer then variables c ++ [.zero] else variables c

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

theorem semantic (a : Algebra α) (op : AssetAccess.Op) (b : Nat → Expr) :
    CodePublish.inputs (number op) (fun i => eval a (b i)) =
      (CodePublish.inputs (number op) b).map (eval a) := by
  cases op <;> rfl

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
    exact ⟨_,CodeSelection.prepared a h,by rw [semantic,same]⟩

end SoraSwap.CodeOrigin

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeDisclosure
import SoraSwap.CodeSignature
import SoraSwap.CodeTrace

/-!
A call record is a proposed decoding. Its storage key, address schema,
register sources, literal binding, child ordinal and widths must agree
with the two raw images. The child hash is supplied separately.
-/
namespace SoraSwap.CodeLink
open CodeImage (File header text)
open CodePassage (Site Marks distance)
open CodePolicy (Loaded)
open AssetAccess (Entry)

structure Call where
  site : Site
  shape : CodeOperands.Shape
  ordinal : Nat
  sig : CodeSignature.Signature
  entry : Nat

structure Group where
  key : String
  child : Nat
  distances : Nat
  labels : Nat
  calls : List Call

def Group.marks (g : Group) : Marks :=
  ⟨g.distances,g.labels,g.calls.map Call.site⟩

def accept (f child : File) (bundle : List Entry) (hash : Nat) (g : Group) (c : Call) :=
  let x := c.shape
  CodeFlow.instruction (text f) c.site.pc == .host 0xa9 &&
    CodeOperands.check f c.site.pc (distance g.marks c.site.pc) x &&
    decide (CodeDisclosure.Opening f c.site.pc (distance g.marks c.site.pc) x) &&
    CodeDisclosure.check f g.key c.site.name c.site.pc (distance g.marks c.site.pc) &&
    CodeBinding.stateKey f x.key == some g.key && CodeBinding.addressSchema f x.schema &&
    decide (CodeBinding.decode f x.binding = some ⟨hash,c.ordinal⟩) &&
    CodeSignature.inspect child c.ordinal == some c.sig &&
    c.site.name == child.owner ++ "." ++ c.sig.method &&
    x.inputs == c.sig.inputs && x.outputs == c.sig.outputs &&
    bundle[c.entry]?.any fun e => e.name == c.site.name && e.mutable == !c.sig.view

structure Bound (f child : File) (bundle : List Entry) (hash : Nat) (g : Group) (c : Call) : Prop where
  word : CodeFlow.instruction (text f) c.site.pc = .host 0xa9
  ready : CodeOperands.Ready f c.site.pc (distance g.marks c.site.pc) c.shape
  opening : CodeDisclosure.Opening f c.site.pc (distance g.marks c.site.pc) c.shape
  protectedCall : CodeDisclosure.Protected f g.key c.site.name c.site.pc
    (distance g.marks c.site.pc) c.shape
  slot : CodeBinding.stateKey f c.shape.key = some g.key
  schema : CodeBinding.addressSchema f c.shape.schema = true
  binding : CodeBinding.decode f c.shape.binding = some ⟨hash,c.ordinal⟩
  signature : CodeSignature.inspect child c.ordinal = some c.sig
  named : c.site.name = child.owner ++ "." ++ c.sig.method
  args : c.shape.inputs = c.sig.inputs
  results : c.shape.outputs = c.sig.outputs
  declared : ∃ e ∈ bundle, e.name = c.site.name ∧ e.mutable = !c.sig.view
  directory : (CodeHeader.entries (header child))[c.ordinal]? = some (c.sig.method,c.sig.pc)

variable {f child : File} {bundle : List Entry} {hash : Nat} {g : Group} {c : Call}

theorem bound (ok : accept f child bundle hash g c = true) :
    Bound f child bundle hash g c := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨word,setup⟩,opening⟩,disclosure⟩,slot⟩,schema⟩,binding⟩,sig⟩,named⟩,args⟩,results⟩,found⟩ := ok
  refine ⟨word,CodeOperands.ready setup,opening,
    CodeDisclosure.protectedCall (CodeDisclosure.reviewed setup disclosure),slot,schema,binding,sig,named,args,results,?_,
    (CodeSignature.verified sig).1⟩
  cases h : bundle[c.entry]? with
  | none => simp [h] at found
  | some e => exact ⟨e,List.mem_of_getElem? h,by simpa [h] using found⟩

end SoraSwap.CodeLink

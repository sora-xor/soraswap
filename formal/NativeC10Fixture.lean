/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Publisher

/-!
Lift three independently computed observations (frame decoding,
selector projection, and compiler image projection) to the encoder
used at publication. Neither the budget nor the dataspace is fixed.
-/
namespace SoraSwap.NativeC10Fixture
open NoritoChecksum (Bytes)
open CodeC10Policy (Loaded)
open CodeC10Selectors (Table)
open CodeC10Registry (Verified digest)
open NativeC10Envelope (Slots parse)
open NativeC10Publisher (encode)
open NativeC10Manifest (Body expected)

def Checked (files : List Loaded) (codes : List Nat) (tables : List Table)
    (i : Nat) (message : Bytes) :=
  ∃ f code tab, files[i]? = some f ∧ codes[i]? = some code ∧ tables[i]? = some tab ∧
    digest f = code ∧
    ∀ cap (space : UInt64) (b : Body), encode files codes cap b = some message ↔
      message.length ≤ cap ∧ b = ⟨expected ⟨space,code⟩ tab,message⟩

variable {files : List Loaded} {codes : List Nat} {tables : List Table}
  {i limit : Nat} {packet : Slots} {message : Bytes}

theorem checked (ok : Verified files codes)
    (read : parse limit message = some packet)
    (fields : (tables[i]?.any fun tab => codes[i]?.any fun code =>
      decide (NativeC10Descriptors.projection packet = some (expected ⟨9,code⟩ tab))) = true)
    (image : (files[i]?.any fun file => codes[i]?.any fun code =>
      decide (NativeC10Projection.project file code = some packet)) = true) :
    Checked files codes tables i message := by
  simp only [Option.any_eq_true,decide_eq_true_eq] at fields image
  obtain ⟨tab,table,code,key,typed⟩ := fields
  obtain ⟨f,found,code',other,built⟩ := image
  cases Option.some.inj (key.symm.trans other)
  have computed := congrArg (fun xs => xs[i]?) ok.computed
  simp only [List.getElem?_map,found,key,Option.map_some,Option.some.injEq] at computed
  have canonical := NativeC10Envelope.exact.mp read
  have included := List.mem_of_getElem? found
  have derived := NativeC10Projection.derived.mp built
  refine ⟨f,code,tab,found,key,table,computed,?_⟩
  intro cap space b
  have witness : NativeC10Publisher.Encoded files limit
      ⟨expected ⟨space,code⟩ tab,message⟩ message :=
    ⟨rfl,packet,f,code,canonical,typed,rfl,included,computed,derived⟩
  rw [NativeC10Publisher.exact ok]
  constructor
  · intro hit
    have same := NativeC10Publisher.determined hit witness
    obtain ⟨_,_,_,bound,_⟩ := hit.content
    exact ⟨bound.admitted,same⟩
  · rintro ⟨fits,rfl⟩
    exact ⟨rfl,packet,f,code,⟨fits,canonical.payload,canonical.lengths,canonical.exactBytes⟩,
      typed,rfl,included,computed,derived⟩

end SoraSwap.NativeC10Fixture

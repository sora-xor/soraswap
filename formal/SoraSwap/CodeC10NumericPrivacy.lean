/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10IntervalOutput
import SoraSwap.NumericPointer

/-! Use staged decoding at nested numeric inputs and returns, then
exclude the complete returned envelope, numeric frame and display
spellings from the checked response prefixes. -/
namespace SoraSwap.CodeC10NumericPrivacy
open NumericScalar (Scalar Kind Valid value)
open NumericFrame (frame envelope)
open NoritoChecksum (Bytes)
open CodeC10MemoryPort (ReadPort)
open CodeC10BytePC (Word)
open CodeC10ChildCapture (Accessible)
open CodeC10DeliveryOutput (display Excluded)
open ResponseTokens (Codecs forms)
open IdSyntax (Profile)
open ClientEcho (utf8)
variable {wire raw bs : Bytes} {xs : List Bytes} {x : Scalar} {p : Profile}
    {d : UInt16} {c : Codecs} {port : ReadPort} {w : Word} {k : Kind}

def pointer (port : ReadPort) (w : Word) (k : Kind) : Option Scalar := do
  guard (w.toNat ≠ 0)
  let raw ← CodeC10ArgumentBytes.envelope (fun i => (port i).getD 0) w.toNat
  guard (w.toNat + raw.length < 2^64 ∧
    (List.range raw.length).all fun i => (port (w.toNat+i)).isSome)
  let x ← NumericPointer.parse raw
  guard (x.kind = k)
  return x

theorem same : pointer = CodeC10ChildCapture.pointer := by
  funext port w kind
  simp only [pointer,CodeC10ChildCapture.pointer,NumericPointer.same]

theorem captured (ok : pointer port w k = some x) :
    Valid x ∧ x.kind = k ∧ Accessible port w x ∧
    NumericStage.decode k (frame x) = some x := by
  rw [same] at ok
  obtain ⟨valid,kind,atPort⟩ := CodeC10ChildCapture.captured ok
  exact ⟨valid,kind,atPort,NumericStage.exact.mpr ⟨valid,kind,rfl⟩⟩

theorem shown (ok : NumericPointer.parse wire = some x) (p : Profile) (d : UInt16) :
    display p d wire = some (value x).text := by
  obtain ⟨valid,rfl⟩ := NumericPointer.exact.mp ok
  have parts := PointerEnvelope.exact.mpr ⟨NumericFrame.fits valid,rfl⟩
  have first : NumericFrame.tag x.kind ≠ 6 := by cases x.kind <;> decide
  have second : ¬ NumericFrame.tag x.kind < 16 := by cases x.kind <;> decide
  rw [NumericPointer.same] at ok
  unfold envelope at ok ⊢
  simp only [display,parts,bind,Option.bind_some,ite_eq_right first,ite_eq_right second,ok,pure]

def Hidden (needle bs : Bytes) :=
  ¬List.IsInfix needle bs ∧ ¬List.IsInfix needle (OutputEscapes.decode bs)

theorem protectedValue (proof : Excluded p d c raw xs) (hit : wire ∈ xs)
    (ok : NumericPointer.parse wire = some x) (pre : List.IsPrefix bs raw) :
    Hidden wire bs ∧ Hidden (frame x) bs ∧
      ∀ form ∈ forms c (value x).text, form ≠ "" → Hidden (utf8 form) bs := by
  refine ⟨CodeC10DeliveryOutput.binary proof hit pre,?_,fun _ mem active =>
    CodeC10DeliveryOutput.text proof hit (shown ok p d) mem active pre⟩
  apply proof wire hit _ _ bs pre
  obtain ⟨valid,rfl⟩ := NumericPointer.exact.mp ok
  have nonempty : (frame x).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro nil
    have len := NumericFrame.frame_size x
    rw [nil,List.length_nil] at len
    omega
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp [envelope,PointerEnvelope.recovered (NumericFrame.fits valid).1,nonempty]


open CodeC10DeliveryOutput (Internal needles)
open CodeC10IntervalOutput (Protected)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)

def Representations (c : Codecs) (x : Scalar) : List Bytes :=
  envelope x :: frame x ::
    (((forms c (value x).text).filter fun s => !s.isEmpty).map utf8)

theorem allForms (p : Profile) (d : UInt16) (c : Codecs) (ok : NumericPointer.parse wire = some x) :
    needles p d c wire = Representations c x := by
  have text := shown ok p d
  obtain ⟨valid,rfl⟩ := NumericPointer.exact.mp ok
  have nonempty : (frame x).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro nil
    have len := NumericFrame.frame_size x
    rw [nil,List.length_nil] at len
    omega
  have cap := (NumericFrame.fits valid).1
  unfold envelope at text
  simp only [needles,Representations,text,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,envelope,PointerEnvelope.recovered cap,nonempty,Bool.false_eq_true,↓reduceIte]
  rfl

def Screened (p : Profile) (c : Codecs) (ts : List Tree) (raw : Bytes) :=
  ∀ j, Internal j ts → ∃ ks rows, CodeC10DeliverySchema.plan j.source.name = some ks ∧
    CodeC10DeliveryPacket.collect p j ks = some rows ∧
    ∀ wire ∈ rows, ∀ x, NumericPointer.parse wire = some x →
      CodeC10IntervalOutput.Hidden (Representations c x) raw

theorem screened {n : Nat} {j : Invocation} {r : CodeC10Exposure.Run n Word} {ts : List Tree}
    {t : AssetIntent.Ticket} {secrets : ClientEcho.Credentials} {idle : List Nat}
    {texts keys : List String} {front back : Bytes}
    (proof : Protected p d j r ts t c secrets idle texts keys front back raw) :
    Screened p c ts raw := by
  intro child mem
  obtain ⟨ks,rows,plan,got,_,safe⟩ := proof.children child mem
  refine ⟨ks,rows,plan,got,?_⟩
  intro wire hit x parsed
  rw [← allForms p d c parsed]
  exact safe wire hit

end SoraSwap.CodeC10NumericPrivacy

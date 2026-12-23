/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Output

/-!
Two synthetic registration batches with public labels. The dummy
private text can appear for the first time at the boundary between
their predicted packets. There are no signer events in this fixture.
-/
namespace SoraSwap.NativeC10OutputExample

open NativeC10Output (predict channels check protectedOutput)
open NativeC10Verification (Public)
open CodeC10Privacy (Channel Packet stream)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open SignerTimeline (Population Event)

theorem split {p : Population} {es : List (Event p)} {idle : List Nat}
    {c : Codecs} {k : Credentials} {texts : List String} {t : String}
    {left right : List Packet} {before x y after : Bytes} {ch : Channel}
    (listed : t ∈ texts) (nonempty : t ≠ "") (parts : utf8 t = x ++ y)
    (first : stream ch left = before ++ x) (last : stream ch right = y ++ after) :
    check c k es idle texts (left ++ right) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have safe := protectedOutput pass ch (stream ch (left ++ right)) (by simp)
  apply (safe.data t listed t nonempty (Or.inl rfl)).1
  exact ⟨before,after,by rw [CodeC10Boundary.stream_append,first,last,parts]; simp [List.append_assoc]⟩

def names : CodePublicFrame.Names 1 := ⟨fun i => if i = 1 then "A" else "p",fun _ => "user"⟩
def literals : CodeC10Exposure.Literals := ⟨"","SALE","29","1"⟩
def first : Public 1 := ⟨[⟨1,.registerOnce⟩],["chi"],[⟨0,none,none⟩]⟩
def last : Public 1 := ⟨[⟨2,.registerOnce⟩],["s"],[⟨0,none,none⟩]⟩
def joined : Public 1 :=
  ⟨first.journal ++ last.journal,first.homes ++ last.homes,first.tags ++ last.tags⟩
def left := predict names literals first
def right := predict names literals last
def both := predict names literals joined

def codecs : Codecs := ⟨id,id,id⟩
def inputs (t : String) : Credentials := ⟨none,none,[t]⟩
def scan (p : Population) (t : String) :=
  check codecs (inputs t) (p := p) [] [] [t]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem predicted :
    first.complete = true ∧ last.complete = true ∧ joined.complete = true ∧
    both = left ++ right ∧
    stream .publication left = utf8 "Achi" ∧ stream .publication right = utf8 "ps" ∧
    stream .frame both = utf8 "ASALE291chipSALE291s" ∧
    stream .combined both = utf8 "AchiASALE291chipspSALE291s" := by
  decide +kernel

theorem separate (p : Population) :
    scan p "chip" left = true ∧ scan p "chip" right = true ∧
    scan p "chip" both = false ∧ scan p "chop" both = true := by
  simp only [scan,check,CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

/-- Each input singles out a different capture mode. -/
def modes (t : String) :=
  [Channel.publication,.frame,.combined].map fun ch =>
    CodeC10Prefixes.read codecs (inputs t) CodeC10Scan.start (channels both ch)

theorem isolated (p : Population) :
    modes "Achip" = [false,true,true] ∧
    modes "chipS" = [true,false,true] ∧
    modes "1chips" = [true,true,false] ∧
    scan p "Achip" both = false ∧ scan p "chipS" both = false ∧
    scan p "1chips" both = false := by
  simp only [scan,check,CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

/-- Synthetic observer labels can fragment an escape across batches. -/
def ending (home : String) := predict names literals {first with homes := [home]}
def starting (asset : String) :=
  predict {names with asset := fun _ => asset} literals last

theorem decoded (p : Population) :
    scan p "a" (ending "\\u00") = true ∧ scan p "a" (starting "61") = true ∧
    OutputEscapes.decode (stream .publication (ending "\\u00" ++ starting "61")) = utf8 "Aas" ∧
    scan p "a" (ending "\\u00" ++ starting "61") = false ∧
    scan p "a" (ending "\\u00" ++ starting "62") = true := by
  simp only [scan,check,CodeC10Prefixes.approve,PrivateCoverage.ready,List.all_nil]
  decide +kernel

/-- A read stopping just after the backslash in the next packet
reveals a match which the completed newline escape no longer shows. -/
theorem interrupted (p : Population) :
    let packets := ending "\\u0061" ++ starting "\\n"
    scan p "a\\" (ending "\\u0061") = true ∧ scan p "a\\" (starting "\\n") = true ∧
    CodeC10Readback.approve codecs (inputs "a\\") (p := p) [] [] ["a\\"] (channels packets) = true ∧
    scan p "a\\" packets = false := by
  simp only [scan,check,CodeC10Prefixes.approve,CodeC10Readback.approve,
    PrivateCoverage.ready,List.all_nil]
  decide +kernel

end SoraSwap.NativeC10OutputExample

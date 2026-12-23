/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineCurl
import SoraSwap.InlineExamples

/-!
Synthetic anonymous diagnostic release. JSON and URL encoders are identity
functions in this fixture. Curl still uses the standard Base64 encoder.
-/
namespace SoraSwap.InlineCurlExample

open SignedExample (sk)
open InlineExamples (account pair)
open ClientEcho (utf8)
open ClientEcho.Projection (passed)
open CurlBinding.Projection (descriptor read base64)
open CurlRelease (Capture)
open CurlRelease.Projection (codecs release files)

def c : ResponseTokens.Codecs := ⟨id,id,id⟩
def capture : Capture := ⟨(true,[]),(true,[]),(true,[]),[(true,utf8 "ok")]⟩
def echo := { capture with stderr := (true,sk.val) }
def failed := { capture with stderr := (false,[]) }

private theorem bytes (s : String) : s.length ≤ (utf8 s).length := by
  have bound (xs : List Char) : xs.length ≤ (String.ofList xs).utf8ByteSize := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons h t ih =>
      rw [String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton,
        List.length_cons]
      have := h.utf8Size_pos
      omega
  change s.length ≤ s.toByteArray.size
  rw [String.size_toByteArray]
  simpa [String.length_toList] using bound s.toList

private theorem long {s : String} (nonempty : base64 s ≠ "") :
    ¬ List.IsInfix (utf8 (base64 s)) [111,107] := by
  have size : (base64 s).length = 4 * (((utf8 s).length + 2) / 3) :=
    (SignatureEncoding.shape _).1
  have nz : (base64 s).length ≠ 0 := fun h => nonempty (String.length_eq_zero_iff.mp h)
  intro hit
  have le : (base64 s).length ≤ 2 := Nat.le_trans (bytes _) hit.length_le
  omega

private theorem inspected {fs : List CurlRelease.File}
    (complete : ∀ f ∈ fs, f.1 = true)
    (raw : List.IsInfix (fs.map Prod.snd).flatten [111,107])
    (decoded : List.IsInfix (OutputEscapes.decode (fs.map Prod.snd).flatten) [111,107]) :
    passed (codecs c) (account pair) fs = true := by
  have simple : passed c (account pair) [(true,utf8 "ok")] = true :=
    InlineExamples.clean (.inr (.inr rfl))
  obtain ⟨_,_,tokens,seeds⟩ := (ClientEcho.passed_iff _).mp simple
  have same {s : String} (h : ClientEcho.Seed (codecs c) (account pair) s) :
      ClientEcho.Seed c (account pair) s := by
    rw [← ClientEcho.seeds_iff] at h ⊢
    exact h
  apply (ClientEcho.passed_iff _).mpr
  refine ⟨complete,Nat.le_trans raw.length_le (by decide),?_,?_⟩
  · rintro u ⟨nonempty,t,selected,form⟩
    have miss : ¬ List.IsInfix (utf8 u) [111,107] := by
      have kinds : u = t ∨ u = base64 t := by simpa [codecs,c] using form
      rcases kinds with rfl | rfl
      · exact (tokens _ ⟨nonempty,_,same selected,.inl rfl⟩).1
      · exact long nonempty
    exact ⟨fun hit => miss (hit.trans raw),fun hit => miss (hit.trans decoded)⟩
  · intro t selected key parsed
    have safe : SeedEcho.Safe key [111,107] := (seeds _ (same selected) key parsed).1
    exact ⟨safe.substream raw,safe.substream decoded⟩

theorem success :
    release c (account pair) (read none (some (descriptor none))) capture false false =
      some [utf8 "ok",[],[]] := by
  apply CurlRelease.released_iff.mpr
  have ok : List.IsInfix (utf8 "ok") [111,107] := ⟨[],[],rfl⟩
  refine ⟨rfl,inspected (by simp [files,capture]) ok ok,?_,by simp,rfl⟩
  intro f mem
  simp [files,capture] at mem
  rcases mem with rfl | rfl
  · exact inspected (by simp) List.nil_infix List.nil_infix
  · exact inspected (by simp) ok ok

theorem echo_refused :
    release c (account pair) (read none (some (descriptor none))) echo false false = none := by
  apply CurlRelease.rejected_iff.mpr
  exact .inr (.inr (.inl ⟨echo.stderr,by simp [files],InlineExamples.suppressed _⟩))

theorem failed_read :
    release c (account pair) (read none (some (descriptor none))) failed false false = none := by
  exact CurlRelease.failed_read (f := failed.stderr) (by simp [files]) rfl

end SoraSwap.InlineCurlExample

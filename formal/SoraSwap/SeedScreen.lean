/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedCut
import SoraSwap.SeedFraming
import SoraSwap.CurlRelease

/-! Strengthen the existing binary, hexadecimal and whole-token checks
with a two-step test for a known seed in a larger Base64 field. -/
namespace SoraSwap.SeedScreen
open Privacy (Bytes)
open SigningBoundary (Seed)
open SeedCompact (compact)
open SeedBlocks (blocks)
open SeedFraming (patterns)
open OutputEscapes (decode)
open CurlRelease (Reading)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected stream)

def found (key : Seed) (raw : Bytes) :=
  let v := compact raw
  ((blocks key).any fun b => decide (List.IsInfix b v)) &&
    ((patterns key).any fun w => decide (List.IsInfix w v))

def clear (tokens : List String) (raw : Bytes) :=
  !(tokens.filterMap (SigningKeys.Projection.parse .secret)).any fun key =>
    found key raw || found key (decode raw)

def clean (tokens : List String) (raw : Bytes) :=
  SeedEcho.Projection.clean tokens raw && clear tokens raw

def passed (c : Codecs) (k : Credentials) (files : List (Bool × Bytes)) :=
  ClientEcho.Projection.passed c k files && clear (selected c k) (stream files).2

def Screened (key : Seed) (raw : Bytes) :=
  found key raw = false ∧ found key (decode raw) = false

variable {key : Seed} {raw part bs : Bytes} {tokens : List String} {token : String}
  {c : Codecs} {k : Credentials} {fs : List (Bool × Bytes)}

theorem detected : found key raw = true ↔
    (∃ b ∈ blocks key, List.IsInfix b (compact raw)) ∧
    ∃ w ∈ patterns key, List.IsInfix w (compact raw) := by
  simp [found]

theorem checked : clear tokens raw = true ↔
    ∀ token ∈ tokens, ∀ key, SigningKeys.Projection.parse .secret token = some key →
      Screened key raw := by
  simp only [clear,Bool.not_eq_true',List.any_eq_false,List.mem_filterMap,
    Bool.or_eq_true,not_or,Bool.not_eq_true,Screened]
  constructor
  · exact fun h t mem key parse => h key ⟨t,mem,parse⟩
  · exact fun h key ⟨t,mem,parse⟩ => h t mem key parse

theorem combined : clean tokens raw = true ↔
    ∀ token ∈ tokens, ∀ key, SigningKeys.Projection.parse .secret token = some key →
      (SeedEcho.Safe key raw ∧ SeedEcho.Safe key (decode raw)) ∧ Screened key raw := by
  rw [clean,Bool.and_eq_true,SeedEcho.clean_iff,checked]
  exact ⟨fun h t m k p => ⟨h.1 t m k p,h.2 t m k p⟩,fun h =>
    ⟨fun t m k p => (h t m k p).1,fun t m k p => (h t m k p).2⟩⟩

theorem selectedKey (ok : passed c k fs = true)
    (sel : ClientEcho.Seed c k token) (p : SigningKeys.Projection.parse .secret token = some key) :
    Screened key (fs.map Prod.snd).flatten := by
  obtain ⟨old,extra⟩ := Bool.and_eq_true_iff.mp ok
  have success : (stream fs).1 = true := by
    simp only [ClientEcho.Projection.passed,Bool.and_eq_true] at old
    exact old.1.1.1
  rw [ClientEcho.bytes_read success] at extra
  exact checked.mp extra _ (ClientEcho.seeds_iff.mpr sel) key p

theorem sub (ok : found key raw = false) (h : List.IsInfix part raw) : found key part = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨⟨b,m,g⟩,⟨w,n,f⟩⟩ := detected.mp yes
  have full := (detected (key := key) (raw := raw)).mpr
    ⟨⟨b,m,g.trans (SeedCompact.inside h)⟩,⟨w,n,f.trans (SeedCompact.inside h)⟩⟩
  exact Bool.noConfusion (ok.symm.trans full)

theorem initial (ok : Screened key raw) (h : List.IsPrefix part raw) : Screened key part := by
  refine ⟨sub ok.1 h.isInfix,Bool.eq_false_iff.mpr ?_⟩
  intro yes
  obtain ⟨⟨b,m,g⟩,⟨w,n,f⟩⟩ := detected.mp yes
  have no : (92 : UInt8) ∉ b := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact CurlPrefixes.encoded _
  have full := (detected (key := key) (raw := decode raw)).mpr
    ⟨⟨b,m,SeedCut.initial (Nat.le_of_eq (SeedBlocks.width m).symm) no h g⟩,
     ⟨w,n,SeedCut.initial (Nat.le_trans (by decide : 40 ≤ 43) (SeedFraming.width n)) (SeedFraming.slash n) h f⟩⟩
  exact Bool.noConfusion (ok.2.symm.trans full)

theorem reading (ok : Screened key raw) (how : Reading raw bs) :
    found key bs = false := by
  cases how with
  | literal => exact ok.1
  | decoded => exact ok.2
  | quoted hit enc => exact sub ok.2 (OutputEscapes.quoted enc _ hit)

def Hidden (key : Seed) (view : Bytes) :=
  ∀ {wire raw : Bytes}, List.IsInfix wire view → SeedCompact.Spells wire raw →
    ¬List.IsInfix key.val raw

theorem hidden (ok : found key raw = false) : Hidden key raw := by
  intro wire message h spell leak
  obtain ⟨b,m,a⟩ := SeedBlocks.embedded leak
  obtain ⟨w,n,d⟩ := SeedFraming.embedded leak
  have full : found key wire = true := detected.mpr
    ⟨⟨b,m,SeedCompact.retained spell (SeedBlocks.unpadded m) a⟩,
      ⟨w,n,SeedCompact.retained spell (SeedFraming.unpadded n) d⟩⟩
  exact Bool.noConfusion ((sub ok h).symm.trans full)

theorem protectedKey (ok : Screened key raw) (pre : List.IsPrefix part raw)
    (how : Reading part bs) : Hidden key bs :=
  hidden (reading (initial ok pre) how)

theorem scanned (ok : passed c k fs = true)
    (sel : ClientEcho.Seed c k token) (p : SigningKeys.Projection.parse .secret token = some key)
    (pre : List.IsPrefix part (fs.map Prod.snd).flatten) (how : Reading part bs) :
    Hidden key bs :=
  protectedKey (selectedKey ok sel p) pre how

theorem short (len : raw.length < 43) (key : Seed) : Screened key raw := by
  have small (x : Bytes) (bound : x.length < 43) : found key x = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨_,m,h⟩ := (detected.mp ok).2
    exact (Nat.not_le_of_lt bound)
      (Nat.le_trans (SeedFraming.width m) (Nat.le_trans h.length_le (SeedCompact.size _)))
  exact ⟨small _ len,small _ (Nat.lt_of_le_of_lt (OutputEscapes.decode_size _) len)⟩

theorem refused {wire msg : Bytes} (sel : ClientEcho.Seed c k token)
    (p : SigningKeys.Projection.parse .secret token = some key)
    (pre : List.IsPrefix part (fs.map Prod.snd).flatten) (how : Reading part bs)
    (hit : List.IsInfix wire bs) (spelling : SeedCompact.Spells wire msg)
    (leak : List.IsInfix key.val msg) : passed c k fs = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact scanned yes sel p pre how hit spelling leak

end SoraSwap.SeedScreen

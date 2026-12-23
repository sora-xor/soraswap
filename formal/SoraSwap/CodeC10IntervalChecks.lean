/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10IntervalOutput

/-! Synthetic response fragments with identity text codecs. No external
credentials are required. -/
namespace SoraSwap.CodeC10IntervalChecks
open SigningFiles (Bytes)
open ClientEcho (utf8 Credentials)
open CodeC10Intervals (check)
open CodeC10ArgumentOutput (clear)
open CodeC10IntervalOutput (Hidden hidden)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def people : SignerTimeline.Population :=
  ⟨id,fun _ => ⟨List.replicate 32 0,by simp⟩,fun _ => ⟨List.replicate 32 0,by simp⟩,
    fun _ => id,fun _ _ => [],fun _ _ _ => none⟩

def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def token (s : String) : Credentials := ⟨none,none,[s]⟩

-- The first two backslashes decode together at byte zero. The interior
-- slice starting at the second backslash decodes to a single A.
def wire : Bytes := utf8 "\\\\u0041!"
def fragment : Bytes := (wire.drop 1).take 6

theorem decoding :
    List.IsInfix fragment wire ∧ OutputEscapes.decode wire = utf8 "\\u0041!" ∧
    OutputEscapes.decode fragment = utf8 "A" := by
  decide +kernel

theorem fields :
    clear [utf8 "A"] wire = true ∧ ¬Hidden [utf8 "A"] wire ∧ Hidden [utf8 "B"] wire := by
  rw [← hidden,← hidden]
  decide +kernel

theorem intervals :
    PrivateCoverage.ready codecs (token "A") (p := people) [] [] ["A"] = true ∧
    CodeC10Prefixes.read codecs (token "A") CodeC10Scan.start [(true,wire)] = true ∧
    PrivateCoverage.scan codecs (token "A") (p := people) [] [] ["A"] [(true,fragment)] = false ∧
    check codecs (token "A") (p := people) [] [] ["A"] wire = false ∧
    check codecs (token "B") (p := people) [] [] ["B"] wire = true := by
  decide +kernel

theorem password :
    check codecs ⟨none,some ("guest","A"),[]⟩ (p := people) [] [] [] wire = false ∧
    check codecs ⟨none,some ("guest","B"),[]⟩ (p := people) [] [] [] wire = true := by
  decide +kernel

-- A synthetic all-zero profile is selected even though it did not sign.
def enrolled := token (SigningKeys.encode .secret true (people.secret 7))

theorem credentials :
    check codecs enrolled (p := people) [] [7] [] (utf8 "ok") = true ∧
    check codecs (token "B") (p := people) [] [7] [] (utf8 "ok") = false ∧
    check codecs enrolled (p := people) [.exposeKey 7] [7] [] [] = false ∧
    check codecs enrolled (p := people) [.exposePassword 7] [7] [] [] = false := by
  decide +kernel

theorem covered {bs view part word : Bytes}
    (cut : List.IsInfix bs (utf8 "ok")) (seen : CurlRelease.Reading bs view)
    (piece : List.IsInfix part view) (form : SignerSpelling.Spelling (people.secret 7) word) :
    ¬List.IsInfix word part :=
  CodeC10Intervals.signer credentials.1 cut seen piece (.inr (by simp)) form

end SoraSwap.CodeC10IntervalChecks

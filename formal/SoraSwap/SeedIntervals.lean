/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedScreen
import SoraSwap.CodeC10Intervals

/-! A response consumer can start reading at any byte, including in
the middle of a JSON escape. Each start needs just one extra scan. -/
namespace SoraSwap.SeedIntervals
open Privacy (Bytes)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected)
open ResponseTokens (Codecs)
open CredentialBinding (Uses)
open SignerTimeline (Population Event)
open CurlRelease (Reading)
open SeedScreen (Screened Hidden clear)

def check (c : Codecs) (k : Credentials) (raw : Bytes) :=
  CodeC10Intervals.starts (clear (selected c k)) raw

def Safe (key : SigningBoundary.Seed) (raw : Bytes) :=
  ∀ bs view part, List.IsInfix bs raw → Reading bs view → List.IsInfix part view → Hidden key part

variable {c : Codecs} {k : Credentials} {raw : Bytes} {tokens : List String}
    {p : Population} {es : List (Event p)} {idle : List Nat} {texts : List String} {i : Nat}

theorem prefixes (x : Bytes) :
    clear tokens x = true ↔ ∀ y, List.IsPrefix y x → clear tokens y = true := by
  constructor
  · intro pass y pre
    exact SeedScreen.checked.mpr fun t mem key parsed =>
      SeedScreen.initial (SeedScreen.checked.mp pass t mem key parsed) pre
  · exact fun h => h _ (List.prefix_refl _)

theorem intervals : check c k raw = true ↔
    ∀ bs, List.IsInfix bs raw → clear (selected c k) bs = true :=
  CodeC10Intervals.fragments prefixes

theorem safe (proof : PrivateCoverage.Complete c k es idle texts)
    (ok : check c k raw = true) (use : Uses es i ∨ i ∈ idle) : Safe (p.secret i) raw := by
  obtain ⟨t,sel,parse⟩ := proof.2.1 i use
  intro bs view part hit seen cut
  have scan := SeedScreen.checked.mp (intervals.mp ok _ hit) _ (ClientEcho.seeds_iff.mpr sel) _ parse
  intro wire msg
  exact SeedScreen.hidden (SeedScreen.sub (SeedScreen.reading scan seen) cut)

theorem withheld {bs view wire msg : Bytes} (proof : PrivateCoverage.Complete c k es idle texts)
    (use : Uses es i ∨ i ∈ idle) (hit : List.IsInfix bs raw) (seen : Reading bs view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret i).val msg) : check c k raw = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact safe proof yes use _ _ _ hit seen cut ⟨[],[],by simp⟩ encoded leak

end SoraSwap.SeedIntervals

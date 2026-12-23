/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentGuard

/-! Test the serialized bytes and what one JSON decoding pass exposes.
Apply the stronger test to normalized private keys in public metadata. -/
namespace SoraSwap.FragmentFields
open Privacy (Bytes)
open ResponseTokens (Codecs)
open ClientEcho (Credentials utf8)
open SigningKeys.Projection (parse)
open SigningBoundary (Seed)
open OutputEscapes (decode)
open CurlRelease.Projection (codecs)
open FragmentGuard (check Protected)
open SignerWire (credentials)
open PublicKeyRole.Projection (fold tagged taggedPair guardsSeed)

def json (c : Codecs) (k : Credentials) (raw : Bytes) :=
  check (codecs c) k raw && check (codecs c) k (decode raw)

def metadata (c : Codecs) (strip : String → String) (secret text : String) :=
  text.toList.all (fun x => decide (32 ≤ x.toNat ∧ x.toNat ≠ 127)) &&
    !tagged text.toList &&
    (secret == "" || strip text != secret) &&
    !taggedPair text.toList &&
    (InlineKey.normalize secret).all fun token =>
      !decide (List.IsInfix ((token.toList.drop 6).map fold) (text.toList.map fold)) &&
      json c (credentials token) text.toUTF8.data.toList

variable {c : Codecs} {k : Credentials} {raw field part view : Bytes}
  {strip : String → String} {secret text token user pass : String} {sk : Seed}

theorem layer (ok : json c k raw = true) (atLayer : field = raw ∨ field = decode raw) :
    check (codecs c) k field = true := by
  obtain ⟨wire,values⟩ := Bool.and_eq_true_iff.mp ok
  rcases atLayer with rfl|rfl
  · exact wire
  · exact values

theorem protectedField (ok : json c k raw = true) (atLayer : field = raw ∨ field = decode raw)
    (sub : List.IsInfix part field) : Protected c k part := by
  exact FragmentGuard.protectedPart (layer ok atLayer) sub

theorem password (ok : json c k raw = true) (selected : k.login = some (user,pass))
    (nonempty : pass ≠ "") (atLayer : field = raw ∨ field = decode raw)
    (sub : List.IsInfix part field) (how : CurlRelease.Reading part view) :
    ¬ List.IsInfix (utf8 pass) view := by
  have good := (protectedField ok atLayer sub).1
  exact (good.2 view how).1 _ ⟨nonempty,pass,.password selected,.inl rfl⟩

theorem selectedKey (ok : metadata c strip secret text = true)
    (chosen : InlineKey.normalize secret = some token) :
    json c (credentials token) text.toUTF8.data.toList = true := by
  simp only [metadata,Bool.and_eq_true,Option.all_eq_true] at ok
  exact (ok.2 token chosen).2

theorem prior (ok : metadata c strip secret text = true) : SeedFields.Safe strip secret text := by
  have scans {t : String} {key : Seed} (chosen : InlineKey.normalize secret = some t)
      (parsed : parse .secret t = some key) :
      SeedEcho.Safe key text.toUTF8.data.toList ∧
      SeedEcho.Safe key (decode text.toUTF8.data.toList) ∧
      SeedScreen.Screened key text.toUTF8.data.toList := by
    have pass := FragmentGuard.fragments.mp (layer (selectedKey ok chosen) (.inl rfl))
      _ (List.infix_refl _)
    obtain ⟨_,u,mem,p⟩ := SignerWire.enrolled (c := c) (SignerWire.direct parsed)
    obtain ⟨_,_,seeds⟩ := CurlPrefixes.single.mp (SeedApproval.checked.mp pass).1
    exact ⟨(seeds u mem _ p).1,(seeds u mem _ p).2,by simpa using SeedScreen.selectedKey pass mem p⟩
  refine ⟨(PublicKeyRole.allowed_iff ..).mp ?_,fun _ h _ p => (scans h p).2.2⟩
  simp only [metadata,Bool.and_eq_true,Option.all_eq_true] at ok
  simp only [PublicKeyRole.Projection.allowed,Bool.and_eq_true,guardsSeed,Option.all_eq_true]
  refine ⟨ok.1,fun t h => ⟨(ok.2 t h).1,SeedEcho.clean_iff.mpr ?_⟩⟩
  intro u mem key parsed
  have eq : u = t := by simpa using mem
  subst u
  exact ⟨(scans h parsed).1,(scans h parsed).2.1⟩

theorem privateRecord (ok : metadata c strip secret text = true)
    (chosen : InlineKey.normalize secret = some token) (parsed : parse .secret token = some sk)
    (atLayer : field = text.toUTF8.data.toList ∨ field = decode text.toUTF8.data.toList)
    (sub : List.IsInfix part field) : SignerWire.Safe c token sk part := by
  exact FragmentGuard.signer (SignerWire.direct parsed) (layer (selectedKey ok chosen) atLayer) sub

end SoraSwap.FragmentFields

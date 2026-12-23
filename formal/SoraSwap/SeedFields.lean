/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedScreen
import SoraSwap.PublicKeyRole

/-! A configured signer and a replacement signer can both have material
excluded from a public key field. Apply the check to rendered metadata
and the origin as well as to the individual public fields. -/
namespace SoraSwap.SeedFields
open SigningKeys.Projection (parse)
open ClientOutput (Encoders Public Secret lines metadataValues)
open PublicKeyRole.Projection (Field Sink candidate)
open PublicKeyRole.Publication (Channel)
open CurlRelease (Reading)
open SeedScreen (clear Screened Hidden)
open SigningBoundary (Seed)
open Privacy (Bytes)

def guarded (secret text : String) :=
  (InlineKey.normalize secret).all fun token => clear [token] text.toUTF8.data.toList

def allowed (strip : String → String) (secret : String) (field : Field) :=
  PublicKeyRole.Projection.allowed strip secret field &&
    match field with
    | .text text => guarded secret text
    | _ => true

def Safe (strip : String → String) (secret text : String) :=
  PublicKeyRole.Safe strip secret text ∧
  ∀ token, InlineKey.normalize secret = some token → ∀ key, parse .secret token = some key →
    Screened key text.toUTF8.data.toList

variable {strip : String → String} {secret text token : String} {key : Seed}
    {e : Encoders} {p : Public} {s : Secret} {out : List String} {dest : Sink}

theorem approved : allowed strip secret (.text text) = true ↔ Safe strip secret text := by
  simp [allowed,PublicKeyRole.allowed_iff,Safe,guarded,Option.all_eq_true,SeedScreen.checked]

theorem safe {bs view : Bytes} (ok : Safe strip secret text)
    (chosen : InlineKey.normalize secret = some token) (parsed : parse .secret token = some key)
    (pre : List.IsPrefix bs text.toUTF8.data.toList) (how : Reading bs view) :
    Hidden key view := by
  intro wire raw
  exact SeedScreen.protectedKey (ok.2 token chosen key parsed) pre how

def render (strip : String → String) (s : Secret) (override : Bool) (text : String) :=
  let effective := if override then s.overrideKey else s.configKey
  if allowed strip (strip effective) (.text text) &&
      allowed strip (strip s.configKey) (.text text) then some text else none

theorem both {override : Bool} {v : String} :
    render strip s override text = some v ↔
      Safe strip (strip (if override then s.overrideKey else s.configKey)) text ∧
      Safe strip (strip s.configKey) text ∧ text = v := by
  simp [render,approved,and_assoc]

def release (strip : String → String) (e : Encoders) (p : Public) (s : Secret) (dest : Sink) :=
  if guarded (strip s.configKey) (candidate p dest)
    then PublicKeyRole.Projection.release strip e p s dest else none

theorem released : release strip e p s dest = some out ↔
    PublicKeyRole.Projection.release strip e p s dest = some out ∧
    Safe strip (strip s.configKey) (candidate p dest) := by
  constructor
  · intro ok
    unfold release at ok
    split at ok
    · rename_i pass
      exact ⟨ok,(PublicKeyRole.published ok).1,by
        simpa [guarded,Option.all_eq_true,SeedScreen.checked] using pass⟩
    · contradiction
  · rintro ⟨ok,_,pass⟩
    have h : guarded (strip s.configKey) (candidate p dest) = true := by
      simpa [guarded,Option.all_eq_true,SeedScreen.checked] using pass
    rw [release,ite_eq_left h,ok]

def treasury (strip : String → String) (e : Encoders) (p : Public) (s : Secret) (other : String) :=
  if allowed strip (strip other) (.text p.treasuryPublic)
    then release strip e p s .treasury else none

theorem treasuryKeys {other : String} (ok : treasury strip e p s other = some out) :
    out = [p.treasuryPublic] ∧ Safe strip (strip other) p.treasuryPublic ∧
    Safe strip (strip s.configKey) p.treasuryPublic := by
  rw [treasury] at ok
  split at ok
  · rename_i check
    obtain ⟨old,config⟩ := released.mp ok
    exact ⟨(PublicKeyRole.published old).2,approved.mp check,config⟩
  · contradiction

def rendered (e : Encoders) (p : Public) (s : Secret) : Channel → String
  | .metadata => e.json (metadataValues p.inputs s)
  | .curl => p.inputs.field "origin"

def publish (strip : String → String) (e : Encoders) (p : Public) (s : Secret) (ch : Channel) :=
  if allowed strip (strip s.configKey) (.text (rendered e p s ch))
    then some (lines e p s (match ch with | .metadata => .metadata | .curl => .curl))
    else none

theorem published {ch : Channel} (ok : publish strip e p s ch = some out) :
    PublicKeyRole.Publication.publish strip e p s ch = some out ∧
    Safe strip (strip s.configKey) (rendered e p s ch) := by
  unfold publish at ok
  split at ok
  · rename_i yes
    have old := (Bool.and_eq_true_iff.mp yes).1
    refine ⟨?_,approved.mp yes⟩
    cases ch <;> simp only [PublicKeyRole.Publication.publish,rendered] at old ⊢ <;>
      rw [ite_eq_left old] <;> exact ok
  · contradiction

end SoraSwap.SeedFields

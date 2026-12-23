/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedDisclosure
import SoraSwap.IdentifierSamples

/-! Rejection checks for noncanonical input, cross-chain substitution, absent and altered records. -/
namespace SoraSwap.MixedControls

open IdSyntax (Profile)
open IdentifierSamples (profile)
open I105.Projection (valid render)
open NoritoChecksum (Bytes)
open MixedBinding (Certified inspect Record)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem names :
    Identifier.read profile 369 .name "" = none ∧
    Identifier.read profile 369 .name "Café" = none ∧
    Identifier.read profile 369 .name "a@b" = none ∧
    Identifier.read profile 369 .name (String.ofList (List.replicate 256 'a')) = none ∧
    IdSyntax.allowed (Char.ofNat 0x202e) = false ∧
    IdSyntax.allowed (Char.ofNat 0x2069) = false := by decide +kernel

theorem domains :
    Identifier.read profile 369 .domain "soraswap." = none ∧
    Identifier.read profile 369 .domain "soraswap.universal." = none ∧
    Identifier.read profile 369 .domain "SoraSwap.universal" = none ∧
    Identifier.read profile 369 .domain "other.universal" = none ∧
    IdSyntax.letter '.' = false := by decide +kernel

theorem asset :
    AssetAddress.parse "4Zust3cNxfvUrJRuFjSMmNXho9rG" = none ∧
    AssetAddress.parse "4Zust3cNxfvUrJRuFjSMmNXho9r" = none ∧
    ¬ AssetAddress.uuid (List.replicate 16 0) := by decide +kernel

variable {p : Profile} {chain other : UInt16} {bs raw : Bytes} {vs : AssetValues.Values}
  {t : AssetIntent.Ticket} {c : SignedCalls.Context} {d : BrowserSubmission.Delivery c}

theorem network (ok : Certified chain d t vs) (h : valid bs = true) (diff : chain ≠ other)
    {key : String} (entry : (key,.account (render other bs)) ∈ vs) (candidate : Option Bytes) :
    inspect p chain t candidate = false := by
  apply ok.refused
  intro allowed
  obtain ⟨x,good,typed,value⟩ := allowed _ entry .account rfl
  cases x with
  | account bytes =>
    have read : Identifier.read p chain .account (render other bs) = some (.account bytes) :=
      Identifier.exact.mpr ⟨good,rfl,AssetValues.Value.account.inj value⟩
    exact diff ((Identifier.account_chain h).mp read).1
  | _ => contradiction

theorem altered (ok : Certified chain d t vs) (r : Record p chain t vs raw)
    (candidate : Option Bytes) (changed : candidate ≠ some raw) :
    inspect p chain t candidate = false := by
  cases h : inspect p chain t candidate with
  | false => rfl
  | true => exact False.elim (changed (ok.unique h ((ok.compare p raw).mpr r)).2)

theorem truncated (ok : Certified chain d t vs) (r : Record p chain t vs raw)
    (n : Nat) (lt : n < raw.length) : inspect p chain t (some (raw.take n)) = false := by
  apply altered ok r
  intro eq
  have len := congrArg List.length (Option.some.inj eq)
  rw [List.length_take] at len
  omega

theorem appended (ok : Certified chain d t vs) (r : Record p chain t vs raw)
    (extra : Bytes) (nonempty : extra ≠ []) :
    inspect p chain t (some (raw ++ extra)) = false := by
  apply altered ok r
  intro eq
  have len := congrArg List.length (Option.some.inj eq)
  rw [List.length_append] at len
  exact nonempty (List.length_eq_zero_iff.mp (by omega))

end SoraSwap.MixedControls

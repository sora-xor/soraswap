/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialGate

/-! These examples test only the two byte screens. Each one-byte fragment
passes alone. Their concatenation spells the synthetic password. -/
namespace SerialFragments
open SoraSwap
open CoverPayment (users modelCodecs)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open WriterCredentials (permitted)
open WalletScreen (test)
set_option Elab.async false

def log : List (Event users) := []
def credentials : Credentials := ⟨none,some ("test","AB"),[]⟩
def first : Bytes := [65]
def second : Bytes := [66]

theorem fragments :
    permitted log modelCodecs credentials [] [] [] first = true ∧
    test modelCodecs credentials [] first = true ∧
    permitted log modelCodecs credentials [] [] [] second = true ∧
    test modelCodecs credentials [] second = true := by
  decide +kernel

theorem password {p : Population} {es : List (Event p)} {forms : ResponseTokens.Codecs}
    {secrets : Credentials} {idle : List Nat} {texts : List String} {rows : List NativeC10Stream.Row}
    {raw : Bytes} {user pwd : String}
    (login : secrets.login = some (user,pwd)) (nonempty : pwd ≠ "")
    (hit : List.IsInfix (utf8 pwd) raw) :
    permitted es forms secrets idle texts rows raw = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have self : List.IsInfix (utf8 pwd) (utf8 pwd) := ⟨[],[],by simp⟩
  exact CodeC10Intervals.password (Bool.and_eq_true_iff.mp pass).1 hit .literal self login nonempty self

theorem joined :
    first ++ second = utf8 "AB" ∧
    test modelCodecs credentials [] (first ++ second) = true ∧
    permitted log modelCodecs credentials [] [] [] (first ++ second) = false := by
  refine ⟨rfl,by decide +kernel,?_⟩
  exact password (user := "test") (pwd := "AB") rfl (by decide) ⟨[],[],rfl⟩

theorem reversed :
    permitted log modelCodecs credentials [] [] [] (second ++ first) = true ∧
    test modelCodecs credentials [] (second ++ first) = true := by
  decide +kernel

open Lean in
run_elab do
  for name in #[`SerialFragments.fragments,
      `SerialFragments.password,
      `SerialFragments.joined,
      `SerialFragments.reversed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialFragments

/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Iroha.Isi.Asset.NumericGuards

/-!
Registration arguments r12 and r13, interpreted as unsigned words.
The limited count stored by the numeric handler is the number of
additional calls beyond the first. The host word carries the whole count.
-/
namespace SoraSwap.NativeRegistration

open Iroha (NumericSpec)
open Iroha.Isi.Asset.Numeric (Mintability remaining consume)

def specWord (s : NumericSpec) : Nat :=
  match s.scale with
  | none => 0
  | some n => n + 1

def readSpec (w : Nat) : Option NumericSpec :=
  if w = 0 then some ⟨none⟩ else
  if w - 1 < 2 ^ 32 ∧ w - 1 ≤ Iroha.maxScale then some ⟨some (w - 1)⟩ else none

def scaleValid (s : NumericSpec) := ∀ n, s.scale = some n → n ≤ 28

theorem spec_iff (w : Nat) (s : NumericSpec) :
    readSpec w = some s ↔ scaleValid s ∧ w = specWord s := by
  obtain ⟨_ | n⟩ := s <;> simp [readSpec,scaleValid,specWord,Iroha.maxScale] <;>
    split <;> simp <;> omega

def mintWord : Mintability → Nat
  | .infinitely => 0
  | .once => 1
  | .never => 2
  | .limited n => ((n + 1) <<< 2) ||| 3

def valid : Mintability → Prop
  | .limited n => n + 1 < 2 ^ 32
  | _ => True

def readMint (w : Nat) : Option Mintability :=
  let payload := w >>> 2
  let tag := w &&& 3
  if tag = 0 ∧ payload = 0 then some .infinitely else
  if tag = 1 ∧ payload = 0 then some .once else
  if tag = 2 ∧ payload = 0 then some .never else
  if tag = 3 ∧ payload < 2 ^ 32 ∧ 0 < payload then some (.limited (payload - 1))
  else none

theorem limited (n : Nat) : mintWord (.limited n) = (n + 1) * 4 + 3 := by
  rw [mintWord, ← Nat.shiftLeft_add_eq_or_of_lt (i := 2) (by decide), Nat.shiftLeft_eq]

theorem bits (w : BitVec 64) :
    (w &&& 3).toNat = w.toNat % 4 ∧ (w >>> 2).toNat = w.toNat / 4 := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.and_two_pow_sub_one_eq_mod w.toNat 2,rfl⟩

theorem packed (n : BitVec 32) :
    (((BitVec.ofNat 64 n.toNat) <<< 2) ||| 3).toNat = n.toNat * 4 + 3 := by
  have small := n.isLt
  have size : n.toNat < 2^64 := by omega
  have shift : n.toNat <<< 2 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size,
    Nat.mod_eq_of_lt shift]
  change (n.toNat <<< 2 ||| 3) = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 2) (by decide),Nat.shiftLeft_eq]

theorem mint_iff (w : Nat) (p : Mintability) :
    readMint w = some p ↔ valid p ∧ w = mintWord p := by
  have mask : w &&& 3 = w % 4 := Nat.and_two_pow_sub_one_eq_mod w 2
  simp only [readMint,mask,Nat.shiftRight_eq_div_pow]
  cases p <;> first | rw [limited] | rw [mintWord]
  all_goals
    simp only [valid, show (2:Nat)^2 = 4 from rfl]
    repeat' split
    all_goals simp <;> omega

theorem bounded {w : Nat} {p : Mintability} (ok : readMint w = some p) : w < 2^64 := by
  obtain ⟨available,rfl⟩ := (mint_iff ..).mp ok
  cases p with
  | limited n => rw [limited]; change n + 1 < 2^32 at available; omega
  | _ => decide

theorem sale :
    readSpec 29 = some ⟨some 28⟩ ∧ readMint 1 = some .once ∧
    ∀ s m, readSpec s = some ⟨some 28⟩ → readMint m = some .once → s = 29 ∧ m = 1 := by
  refine ⟨rfl,rfl,?_⟩
  intro s m hs hm
  exact ⟨((spec_iff ..).mp hs).2,((mint_iff ..).mp hm).2⟩

theorem unique (a b : Mintability) (ha : valid a) (hb : valid b) :
    mintWord a = mintWord b ↔ a = b := by
  constructor
  · intro same
    have left := (mint_iff (mintWord a) a).mpr ⟨ha,rfl⟩
    have right := (mint_iff (mintWord a) b).mpr ⟨hb,same⟩
    exact Option.some.inj (left.symm.trans right)
  · exact congrArg mintWord

theorem consume_word {w : Nat} {p q : Mintability}
    (decode : readMint w = some p) (ok : consume p = .ok q) :
    readMint (mintWord q) = some q ∧ (remaining q).map (· + 1) = remaining p := by
  have input := ((mint_iff ..).mp decode).1
  rw [mint_iff]
  cases p with
  | never => contradiction
  | infinitely | once => cases ok; exact ⟨⟨trivial,rfl⟩,rfl⟩
  | limited n =>
    cases n with
    | zero => cases ok; exact ⟨⟨trivial,rfl⟩,rfl⟩
    | succ n =>
      cases ok
      simp only [valid] at input
      exact ⟨⟨show n + 1 < 2^32 by omega,rfl⟩,rfl⟩

theorem boundaries :
    readMint 3 = none ∧ readMint 5 = none ∧ readMint 7 = some (.limited 0) ∧
    readMint (2^34 - 1) = some (.limited (2^32 - 2)) ∧ readMint (2^34 + 3) = none ∧
    readSpec 30 = none := by
  decide +kernel

end SoraSwap.NativeRegistration

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeRegistration.spec_iff, `SoraSwap.NativeRegistration.bits,
      `SoraSwap.NativeRegistration.packed, `SoraSwap.NativeRegistration.mint_iff,
      `SoraSwap.NativeRegistration.bounded, `SoraSwap.NativeRegistration.sale,
      `SoraSwap.NativeRegistration.unique, `SoraSwap.NativeRegistration.consume_word,
      `SoraSwap.NativeRegistration.boundaries] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked canonical spec and mintability registration words and exact mint consumption"

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProfileProxy

/-! The browser servers allow colons inside passwords. Excluding colons
from the login makes the joined UTF-8 bytes and the resulting HTTP Basic
header unambiguous, including when two profiles use different pairs. -/
namespace SoraSwap.ProfileLogin

open ProfileGuard (Registry Login)
open ProfileProxy (joined authorization)
open ClientEcho (utf8)
open ResponseTokens (Auth Codecs)
open CurlBinding (Valid directive_injective)
open SignerAccess (Binding)

def allowedChar (ch : Char) := decide (0x20 ≤ ch.toNat ∧ ch.toNat ≠ 0x7F)

def valid (pair : Login) :=
  decide (pair.1 ≠ "" ∧ pair.2 ≠ "" ∧ ':' ∉ pair.1.toList) &&
    (pair.1 ++ pair.2).toList.all allowedChar

def ready (r : Registry) := r.all fun entry => entry.2.basic.all valid

def bytes (a : Auth) := a.map (fun pair => utf8 (joined pair))

variable {a b : Auth} {pair other : Login} {r : Registry} {env : String}
    {binding : Binding} {c : Codecs}

theorem valid_iff : valid pair = true ↔
    Valid (some pair) ∧ ∀ ch ∈ (pair.1 ++ pair.2).toList, 0x20 ≤ ch.toNat ∧ ch.toNat ≠ 0x7F := by
  obtain ⟨login,pass⟩ := pair
  simp [valid,Valid,allowedChar]
  grind

theorem enrolled (ok : ready r = true) (reg : (env,binding) ∈ r) :
    binding.basic.all valid = true :=
  List.all_eq_true.mp ok _ reg

theorem found (ok : ready r = true) (reg : r.lookup env = some binding) :
    binding.basic.all valid = true := by
  obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp reg
  exact enrolled ok (env := env) (by simp [eq])

theorem wellFormed (ok : a.all valid = true) : Valid a := by
  cases a with
  | none => trivial
  | some pair => exact (valid_iff.mp ok).1

theorem bytes_injective (left : a.all valid = true) (right : b.all valid = true)
    (same : bytes a = bytes b) : a = b := by
  apply directive_injective (wellFormed left) (wellFormed right)
  cases a with
  | none => cases b <;> simp_all [bytes]
  | some x =>
    cases b with
    | none => simp [bytes] at same
    | some y =>
      have eq : utf8 (joined x) = utf8 (joined y) := Option.some.inj same
      obtain ⟨u,pw⟩ := x
      obtain ⟨v,secret⟩ := y
      simp only [joined] at eq
      simp only [CurlBinding.Projection.directive,CurlBinding.Projection.base64,eq]

theorem header_injective (left : a.all valid = true) (right : b.all valid = true)
    (same : authorization c a = authorization c b) : a = b := by
  apply bytes_injective left right
  cases a with
  | none => cases b <;> simp_all [authorization,bytes]
  | some x =>
    cases b with
    | none => simp [authorization] at same
    | some y =>
      have text := congrArg String.toList (Option.some.inj same)
      simp only [String.toList_append] at text
      have enc : SignatureEncoding.encode (utf8 (joined x)) =
          SignatureEncoding.encode (utf8 (joined y)) :=
        String.toList_inj.mp (List.append_cancel_left text)
      exact congrArg some (SignatureEncoding.encode_injective enc)

theorem mismatch (left : valid pair = true) (right : valid other = true) (different : pair ≠ other) :
    utf8 (joined pair) ≠ utf8 (joined other) ∧
    authorization c (some pair) ≠ authorization c (some other) :=
  ⟨fun eq => different (Option.some.inj (bytes_injective (a := some pair) (b := some other)
      left right (congrArg some eq))),
   fun eq => different (Option.some.inj (header_injective left right eq))⟩

end SoraSwap.ProfileLogin

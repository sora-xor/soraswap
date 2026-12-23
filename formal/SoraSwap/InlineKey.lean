/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningKeys

/-!
Project an Ed25519 multihash to the seed token used by the output guards.
The projection accepts mixed hex case, a zero payload and any matching-size
public half. A redaction decision cannot authorize signing.
-/
namespace SoraSwap.InlineKey

open SigningKeys.Projection (parse)
open SigningBoundary (Seed)

def bare (s : String) :=
  if s.toList.take 8 = "ed25519:".toList then String.ofList (s.toList.drop 8) else s

def token (digits : List Char) := String.ofList ("802620".toList ++ digits)

def split (s : String) : Option (String × Option String) :=
  if (parse .secret s).isSome then some (s,none) else
    let xs := s.toList
    let secret := token ((xs.drop 6).take 64)
    let pub := token (xs.drop 70)
    if xs.take 6 = "802640".toList ∧ (parse .secret secret).isSome ∧ (parse .secret pub).isSome
    then some (secret,some pub) else none

def normalize (s : String) := (split (bare s)).map Prod.fst

variable {s : String} {k : Seed}

theorem unmarked (ok : parse .secret s = some k) : bare s = s := by
  have tag := ((SigningKeys.parse_iff ..).mp ok).1
  simp only [SigningKeys.Projection.tags,List.mem_singleton] at tag
  unfold bare
  apply ite_eq_right
  intro h
  have first := congrArg (fun xs : List Char => String.ofList (xs.take 6)) h
  simp only [List.take_take,show min 6 8 = 6 from rfl,tag] at first
  contradiction

theorem direct (ok : parse .secret s = some k) : normalize s = some s := by
  simp [normalize,unmarked ok,split,ok]

end SoraSwap.InlineKey

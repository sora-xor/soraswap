/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IdentifierFrame

/-! Finite profile decisions for public test cases only. The accented name and both domain labels are the explicitly reviewed nontrivial decisions. -/
namespace SoraSwap.IdentifierSamples

open IdSyntax (Profile)
open Identifier (Kind)
open NoritoChecksum (Bytes)

def profile : Profile where
  nfc := fun s => s.toList.all (fun c => c.toNat < 128) || s == "Café"
  uts46 := fun s => s == "soraswap" || s == "universal"

def sample (k : Kind) (chain : UInt16) (s : String) (body frame envelope : Bytes) :=
  (Identifier.read profile chain k s).any fun x =>
    decide (IdentifierBody.body x = body) && decide (IdentifierFrame.frame x = frame) &&
      decide (IdentifierFrame.envelope x = envelope)

end SoraSwap.IdentifierSamples

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeContract
import SoraSwap.I105

/-! The ordinary authority field uses the bare AccountId encoding.
Keep the eight-byte length and every identifier byte. Contract protocol
identifiers occupy a different class from Ed25519 signer identifiers. -/
namespace SoraSwap.GrantAccount
open StateRoot (Bytes)
open NoritoChecksum (little)
open I105.Projection (valid)
open QuantityAuthority (digest frame)

def encode (id : Bytes) := little 8 id.length ++ id

def protocol (id : Bytes) := valid id && decide (id.head? = some 20)

def read (raw : Bytes) : Option Bytes :=
  let id := raw.drop 8
  if protocol id && decide (encode id = raw) then some id else none

variable {id other raw : Bytes}

theorem strip (id : Bytes) : (encode id).drop 8 = id :=
  List.drop_left' (NoritoChecksum.length 8 id.length)

theorem injective (same : encode id = encode other) : id = other := by
  simpa only [strip] using congrArg (List.drop 8) same

theorem exact : read raw = some id ↔ protocol id = true ∧ encode id = raw := by
  constructor
  · unfold read
    dsimp only
    split
    · rename_i yes
      intro eq
      cases eq
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
    · intro eq; contradiction
  · rintro ⟨yes,rfl⟩
    simp [read,strip,yes]

theorem size (ok : protocol id = true) : (encode id).length = 58 := by
  rw [encode,List.length_append,NoritoChecksum.length,
    (I105.bounds (Bool.and_eq_true_iff.mp ok).1).1]

theorem separate (ok : protocol id = true) (pk : Bytes) :
    encode id ≠ encode (AccountHeader.identifier pk) := by
  intro eq
  have head := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [injective eq] at head
  exact (by decide : (4 : UInt8) ≠ 20) (Option.some.inj head)

theorem unique (same : digest (encode id) = digest (encode other))
    (safe : ¬ StateRoot.Conflict [frame (encode id)] [frame (encode other)]) : id = other := by
  have h := StateRoot.bind safe List.mem_cons_self List.mem_cons_self (Subtype.ext same)
  exact injective (List.append_cancel_left h)

end SoraSwap.GrantAccount

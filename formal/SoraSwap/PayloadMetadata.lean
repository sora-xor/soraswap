/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadFields
import SoraSwap.CallFrame
import SoraSwap.ArgumentObject

/-! Public contract metadata includes JSON strings for the target and hash and an optional copy of the canonical argument object. -/
namespace SoraSwap.PayloadMetadata

open NoritoChecksum (Bytes)
open ClientEcho (utf8)
open AssetPayload (Fields)
open CallFrame (Call)
open CompactField (pack split vector unpack)
open ArgumentObject (bytes)

abbrev Entry := Bytes × Bytes

def quoted (s : String) := utf8 (String.ofList (BodyCodec.quote s))

def entries (x : Call) (args : Fields) : List Entry :=
  [(utf8 "contract_address",quoted x.address),
   (utf8 "contract_code_hash",quoted (ArgumentHash.hex x.code)),
   (utf8 "contract_entrypoint",quoted x.entrypoint)] ++
   (if args.isEmpty then [] else [(utf8 "contract_payload",bytes args)])

def row (e : Entry) := PayloadFields.encode [pack e.1,pack (pack e.2)]

def entry (bs : Bytes) : Entry :=
  ((split (PayloadFields.readField bs 0)).1,(split (split (PayloadFields.readField bs 1)).1).1)

def build (x : Call) (args : Fields) := vector ((entries x args).map row)

def recover (raw : Bytes) := (unpack raw).map entry

def payload (raw : Bytes) : Bytes := (((recover raw)[3]?).map Prod.snd).getD []

variable {e : Entry} {x : Call} {args : Fields}

theorem one (ok : (row e).length < 16384) : entry (row e) = e := by
  have small := PayloadFields.small (xs := [pack e.1,pack (pack e.2)]) ok
  have a := Nat.lt_of_le_of_lt (PayloadFields.beneath e.1) (small _ List.mem_cons_self)
  have b := Nat.lt_of_le_of_lt (PayloadFields.beneath (pack e.2))
    (small _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c := Nat.lt_of_le_of_lt (PayloadFields.beneath e.2) b
  simp only [entry,row,PayloadFields.field small (n := 0) (bs := pack e.1) rfl,
    PayloadFields.field small (n := 1) (bs := pack (pack e.2)) rfl,
    IdentifierBody.unpack a,IdentifierBody.unpack b,IdentifierBody.unpack c]

theorem count (x : Call) (args : Fields) : (entries x args).length ≤ 4 := by
  cases args <;> simp [entries]

theorem recovered (ok : (build x args).length < 16384) :
    recover (build x args) = entries x args := by
  have all := PayloadFields.vector_small (xs := (entries x args).map row) ok
  have n : ((entries x args).map row).length < 256^8 := by
    have h := count x args
    rw [List.length_map]
    omega
  rw [recover,build,CompactField.restored ⟨n,all⟩,List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro e mem
  exact one (all _ (List.mem_map.mpr ⟨e,mem,rfl⟩))

theorem disclosed (ok : (build x args).length < 16384) :
    payload (build x args) = bytes args := by
  rw [payload,recovered ok]
  cases args <;> rfl

end SoraSwap.PayloadMetadata

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ObjectSize
import SoraSwap.PayloadBinding

/-! Conservative byte budgets for a full call with up to thirteen
arguments and two charge limits. Every compact field in a transaction
in this domain fits in a one- or two-byte length prefix. -/
namespace SoraSwap.TransactionSize

open ClientEcho (utf8)
open NoritoChecksum (Bytes little)
open CompactField (pack short)
open PayloadMetadata (Entry entries row build quoted)
open CallFrame (Call invocation executable Bounded)
open AssetPayload (Fields)
open ArgumentObject (bytes)

theorem row_size (k v : Bytes) : (row (k,v)).length ≤ k.length + v.length + 10 := by
  have h := PayloadFields.limit [pack k,pack (pack v)]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  have a := short k
  have b := short v
  have c := short (pack v)
  change (PayloadFields.encode [pack k,pack (pack v)]).length ≤ _
  omega

theorem code {bs : Bytes} (size : bs.length = 32) :
    (quoted (ArgumentHash.hex bs)).length ≤ 386 := by
  have n := QuotedSize.chars (ArgumentHash.hex bs)
  rw [ArgumentHash.hex,String.toList_ofList,(SigningKeys.decode_digits false _).2,size] at n
  exact n

structure Target (x : Call) : Prop where
  address : (utf8 x.address).length = 60
  method : (utf8 x.entrypoint).length ≤ 80
  hash : x.code.length = 32
  arguments : Bounded x.arguments

variable {x : Call} {args : Fields}

theorem executable_size (ok : Target x) :
    CallFrame.Fits x ∧ (executable x).length ≤ 4860 := by
  obtain ⟨a,m,h,b⟩ := ok
  refine ⟨CallFrame.room h b (by omega),?_⟩
  have n := CallFrame.length x
  have r := CallFrame.option_limit b
  have outer := short (invocation x)
  rw [executable,List.length_append,NoritoChecksum.length]
  omega

theorem metadata (ok : Target x) (input : (bytes args).length ≤ 7035) :
    (build x args).length ≤ 8401 := by
  have a := QuotedSize.bound x.address
  have b := code ok.hash
  have c := QuotedSize.bound x.entrypoint
  rw [ok.address] at a
  have m := ok.method
  have aa := row_size (utf8 "contract_address") (quoted x.address)
  have bb := row_size (utf8 "contract_code_hash") (quoted (ArgumentHash.hex x.code))
  have cc := row_size (utf8 "contract_entrypoint") (quoted x.entrypoint)
  have dd := row_size (utf8 "contract_payload") (bytes args)
  rw [show (utf8 "contract_address").length = 16 from rfl] at aa
  rw [show (utf8 "contract_code_hash").length = 18 from rfl] at bb
  rw [show (utf8 "contract_entrypoint").length = 19 from rfl] at cc
  rw [show (utf8 "contract_payload").length = 16 from rfl] at dd
  have h := PayloadFields.limit ((entries x args).map row)
  change (little 8 _ ++ PayloadFields.encode ((entries x args).map row)).length ≤ _
  rw [List.length_append,NoritoChecksum.length]
  unfold entries at h ⊢
  split <;> rename_i e <;>
    simp only [e,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.length_cons,List.length_nil,List.sum_cons,List.sum_nil] at h ⊢ <;> omega

theorem transaction (r : CallPayload.Parts) (net : r.network.length = 32)
    (account : r.authority.length = 50) (method : r.call.length ≤ 4860)
    (fee : r.fee.length ≤ 266) (metadataBound : r.metadata.length ≤ 8401) :
    (CallPayload.bare r).length ≤ 13660 := by
  have domain : (CallPayload.domain r.network).length = 37 := by
    simp only [CallPayload.domain,List.length_append,NoritoChecksum.length,pack,CompactField.size,net]
    decide
  have identity : (CallFrame.counted r.authority).length = 58 := by
    rw [CallFrame.counted_length,account]
  have ttl : (CallPayload.someTime r.ttl).length = 10 := PayloadFee.gas_size _
  have bound := PayloadFields.limit (CallPayload.fields r)
  rw [CallPayload.bare,CallPayload.fields]
  simp only [CallPayload.fields,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,domain,identity,NoritoChecksum.length,ttl] at bound
  omega

end SoraSwap.TransactionSize

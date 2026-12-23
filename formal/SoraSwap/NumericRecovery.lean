/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericRecord
import SoraSwap.ArgumentObject

/-! Restore the precise canonical byte string from the declaration and the ordered projection. Field names are restored from the ABI, including in mixed signatures. -/
namespace SoraSwap.NumericRecovery

open NumericRecord (restore atoms Atom)
open AssetPayload (Fields)
open AssetABI (Signature Param Complete)
open AssetIntent (Ticket Valid)
open AssetValues (Values decode)
open ArgumentObject (bytes Good)
open NoritoChecksum (Bytes)

def fields (vs : Values) : Fields := vs.map fun pair => (pair.1,pair.2.text)

def recover (params : List Param) (record : List Atom) :=
  (restore params record).map fun vs => bytes (fields vs)

variable {entries : List AssetAccess.Entry} {sigs : List Signature} {t u : Ticket}
  {vs ws : Values} {params : List Param} {network : Bytes} {users : MultiSigner.Directory}

private theorem distinct (ps : Fields) (unique : (ps.map Prod.fst).Nodup) : ps.Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    exact List.nodup_cons.mpr ⟨fun h => unique.1 (List.mem_map.mpr ⟨_,h,rfl⟩),ih unique.2⟩

theorem permutation (abi : Complete entries sigs) (ticket : Valid network users sigs t)
    (ok : decode t.args t.signature.params = some vs) :
    Good (fields vs) ∧ (fields vs).Perm t.args := by
  obtain ⟨_,nd,one,two⟩ := AssetValues.complete abi ticket ok
  have unique : ((fields vs).map Prod.fst).Nodup := by
    rw [fields,List.map_map]; exact nd
  have good := (ArgumentObject.ticket abi ticket).1
  have perm : (fields vs).Perm t.args := by
    apply (List.perm_ext_iff_of_nodup (distinct _ unique) (distinct _ good.1)).mpr
    intro p
    constructor
    · intro mem
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
      exact one x h
    · intro mem
      obtain ⟨v,h,text⟩ := two _ mem
      exact List.mem_map.mpr ⟨_,h,by simp only [text]⟩
  exact ⟨⟨unique,fun k mem => good.2 k ((perm.map Prod.fst).mem_iff.mp mem)⟩,perm⟩

theorem canonical (abi : Complete entries sigs) (ticket : Valid network users sigs t)
    (ok : decode t.args t.signature.params = some vs) :
    recover t.signature.params (atoms vs) = some (bytes t.args) := by
  obtain ⟨good,perm⟩ := permutation abi ticket ok
  rw [recover,NumericRecord.recover ok,Option.map_some]
  exact congrArg some ((ArgumentObject.canonical good (ArgumentObject.ticket abi ticket).1).mpr perm)

theorem same (abi : Complete entries sigs) (left : Valid network users sigs t)
    (right : Valid network users sigs u)
    (a : decode t.args t.signature.params = some vs) (b : decode u.args u.signature.params = some ws)
    (sameParams : t.signature.params = u.signature.params)
    (eq : atoms vs = atoms ws) : bytes t.args = bytes u.args := by
  have recovered := canonical abi left a
  rw [eq,sameParams,canonical abi right b] at recovered
  exact (Option.some.inj recovered).symm

end SoraSwap.NumericRecovery

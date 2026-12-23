/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermit

/-!
Two directions of the meaning of approval lines. Resolve against the
signed strings. Check the typed interpretation in ABI order. Do not
assume injectivity of either resolution function.
-/
namespace SoraSwap.InstructionMeaning
open AssetInstruction
open AssetValues (Value Values parse)

variable {n : Nat} {ρ : Resolution n} {actor : String} {vs : Values} {src : Input}
  {line : Instruction n} {op : Ledger.Op n}

theorem lookup {k text : String} {kind : AssetABI.Kind} {value : Value}
    (read : Decoded src vs) (unique : src.signature.keys.Nodup)
    (field : src.has k kind text) (parsed : parse text kind = some value) :
    vs.lookup k = some value := by
  obtain ⟨shape,entries⟩ := AssetValues.decoded read
  have distinct : (vs.map Prod.fst).Nodup := by
    have names : vs.map Prod.fst = src.signature.keys := by
      rw [AssetABI.Signature.keys,← shape,AssetValues.schema,List.map_map]
      rfl
    rw [names]
    exact unique
  have mem := field.1
  rw [← shape,AssetValues.schema] at mem
  obtain ⟨⟨name,v⟩,hit,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨signed,ok⟩ := entries _ hit
  have same := Option.some.inj (field.2.symm.trans signed)
  have ident : value = v := Option.some.inj (parsed.symm.trans (by rw [same]; exact ok))
  subst value
  obtain ⟨l,r,split⟩ := List.append_of_mem hit
  apply List.lookup_eq_some_iff.mpr
  refine ⟨l,r,split,?_⟩
  rw [split,List.map_append,List.map_cons,List.nodup_append] at distinct
  intro x seen
  apply bne_iff_ne.mpr
  intro h
  exact distinct.2.2 _ (List.mem_map.mpr ⟨x,seen,h.symm⟩) _ List.mem_cons_self rfl

theorem account {a : Account n} {i : Fin n}
    (read : Decoded src vs) (unique : src.signature.keys.Nodup) :
    a.get ρ actor vs = some i ↔ a.means ρ actor src i := by
  refine ⟨Account.correct read,?_⟩
  cases a with
  | fixed => exact congrArg some
  | authority => exact fun h => h
  | param key =>
    rintro ⟨s,field,eq⟩
    rw [Account.get,lookup (value := .account s) read unique field rfl]
    exact eq

theorem asset {a : Asset} {coin : Ledger.Asset}
    (read : Decoded src vs) (unique : src.signature.keys.Nodup) :
    a.get ρ vs = some coin ↔ a.means ρ src coin := by
  refine ⟨Asset.correct read,?_⟩
  cases a with
  | fixed => exact congrArg some
  | param key =>
    rintro ⟨s,field,eq⟩
    rw [Asset.get,lookup (value := .asset s) read unique field rfl]
    exact eq

theorem amount {a : Amount} {q : Nat}
    (read : Decoded src vs) (unique : src.signature.keys.Nodup) :
    a.get vs = some q ↔ a.means src q := by
  refine ⟨Amount.correct read,?_⟩
  cases a with
  | quoted => exact congrArg some
  | param key =>
    rintro ⟨field,qty,_⟩
    have parsed : parse (AssetNumber.magnitude q) .quantity = some (.quantity q) := by
      rw [parse,qty]; rfl
    rw [Amount.get,lookup read unique field parsed]

theorem exact (read : Decoded src vs) (unique : src.signature.keys.Nodup) :
    issue ρ actor vs line = some op ↔ Describes ρ actor src line op := by
  refine ⟨correct read,?_⟩
  intro described
  obtain ⟨coin,action⟩ := op
  cases line <;> cases action <;> try contradiction
  · simp [issue,(asset read unique).mpr described]
  · obtain ⟨a,i,j,q⟩ := described
    simp [issue,(asset read unique).mpr a,(account read unique).mpr i,
      (account read unique).mpr j,(amount read unique).mpr q]
  · obtain ⟨a,i,q⟩ := described
    simp [issue,(asset read unique).mpr a,(account read unique).mpr i,(amount read unique).mpr q]
  · obtain ⟨a,i,q⟩ := described
    simp [issue,(asset read unique).mpr a,(account read unique).mpr i,(amount read unique).mpr q]

end SoraSwap.InstructionMeaning

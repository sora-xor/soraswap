/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterBody

/-!
Inventory of signed fields for public writers in the generated ABI.
Roots are unique globally. Parameter names are unique within each root.
A selection covers a writer when it includes every required name, in any
order. Coverage alone permits extra names and repeated selections.
-/
namespace SoraSwap.CodeC10WriterInventory
open AssetABI (Signature Kind Param Complete)
open AssetAccess (Entry Op Reach)
open AssetSignatures (all)

def covers (s : Signature) (keys : List String) :=
  s.keys.all fun k => keys.contains k

def resolve (root : String) :=
  all.find? fun s => decide (s.root = root)

def selects (root : String) (keys : List String) :=
  (resolve root).any fun s => covers s keys

variable {s : Signature} {keys : List String} {root : String}

theorem covers_iff : covers s keys = true ↔ ∀ k ∈ s.keys, k ∈ keys := by
  simp [covers]

theorem covers_params : covers s keys = true ↔ ∀ p ∈ s.params, p.key ∈ keys := by
  simp [covers_iff,Signature.keys]

theorem canonical (s : Signature) : covers s s.keys = true :=
  covers_iff.mpr fun _ h => h

theorem covers_nil : covers s [] = true ↔ s.params = [] := by
  constructor
  · intro ok
    cases eq : s.params with
    | nil => rfl
    | cons p ps => exact False.elim (List.not_mem_nil (covers_params.mp ok p (by simp [eq])))
  · intro eq
    exact covers_params.mpr (by simp [eq])

theorem omitted {p : Param} (mem : p ∈ s.params) (missing : p.key ∉ keys) :
    covers s keys = false :=
  Bool.eq_false_iff.mpr fun ok => missing (covers_params.mp ok p mem)

def slots := all.flatMap Signature.params

def methods := all.map fun s => (s.root,s.params.length)

def byKind (k : Kind) := (slots.filter fun p => decide (p.kind = k)).length

def ofArity (n : Nat) := (all.filter fun s => decide (s.params.length = n)).map Signature.root

theorem writerCount : all.length = 87 := by decide +kernel

theorem slotCount : slots.length = 196 := by decide +kernel

theorem roots : (all.map Signature.root).Nodup := by decide +kernel

theorem distinct : ∀ s ∈ all, s.keys.Nodup := by
  have checked : all.all (fun s => decide s.keys.Nodup) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using checked

theorem kinds (k : Kind) : byKind k = match k with
    | .quantity => 68
    | .decimal => 3
    | .integer => 55
    | .account => 7
    | .asset => 7
    | .domain => 1
    | .name => 55 := by
  cases k <;> decide +kernel

/-- Counts indexed by arity, including the empty schema and the upper bound. -/
theorem arities : (List.range 14).map (fun n => (ofArity n).length) =
    [3,34,29,6,8,1,1,2,2,0,0,0,0,1] := by decide +kernel

theorem empty : ofArity 0 = ["dlmm_hooks.hook_manager.native_twamm_tick",
    "escrow.conditional_escrow.native_by_call_settle",
    "perps.perps_engine.native_lifecycle_tick"] := by decide +kernel

theorem limit : ∀ s ∈ all, s.params.length ≤ 13 := by
  have checked : all.all (fun s => decide (s.params.length ≤ 13)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using checked

theorem largest : ofArity 13 = ["launchpad.sale_factory.create_token_sale"] := by decide +kernel

theorem arity_iff {n : Nat} : root ∈ ofArity n ↔
    ∃ s ∈ all, s.root = root ∧ s.params.length = n := by
  simp only [ofArity,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨s,⟨mem,size⟩,name⟩
    exact ⟨s,mem,name,size⟩
  · rintro ⟨s,mem,name,size⟩
    exact ⟨s,⟨mem,size⟩,name⟩

theorem maximum : ∃ s ∈ all, s.root = "launchpad.sale_factory.create_token_sale" ∧
    s.params.length = 13 ∧ ∀ t ∈ all, t.params.length ≤ s.params.length := by
  have hit : "launchpad.sale_factory.create_token_sale" ∈ ofArity 13 := by
    rw [largest]; exact List.mem_cons_self
  obtain ⟨s,mem,name,size⟩ := arity_iff.mp hit
  exact ⟨s,mem,name,size,by rw [size]; exact limit⟩

theorem resolve_iff : resolve root = some s ↔ s ∈ all ∧ s.root = root := by
  constructor
  · intro ok
    unfold resolve at ok
    have hit := List.find?_some ok
    exact ⟨List.mem_of_find?_eq_some ok,of_decide_eq_true hit⟩
  · rintro ⟨mem,rfl⟩
    exact WriterBody.declared _ mem

theorem minimum (mem : s ∈ all) (ok : covers s keys = true) :
    s.params.length ≤ keys.length := by
  have sub : s.keys ⊆ keys := fun {_} hit => covers_iff.mp ok _ hit
  simpa only [Signature.keys,List.length_map] using (distinct _ mem).length_le_of_subset sub

theorem selects_iff (hit : resolve root = some s) :
    selects root keys = true ↔ ∀ p ∈ s.params, p.key ∈ keys := by
  rw [selects,hit]
  exact covers_params

theorem position {i : Nat} {p : Param} (atIndex : s.params[i]? = some p) :
    s.keys[i]? = some p.key ∧ p.key ∈ s.keys := by
  have pos : s.keys[i]? = some p.key := by
    rw [Signature.keys,List.getElem?_map,atIndex]
    rfl
  exact ⟨pos,List.mem_of_getElem? pos⟩

/-- Connect reachable effects to the generated signature and its ordered
key list. The certificate relates the supplied entry list to the ABI. -/
theorem writer {entries : List Entry} {e : Entry} {op : Op}
    (cert : Complete entries all) (mem : e ∈ entries) (hit : Reach e.plan op) :
    ∃ s ∈ all, s.root = e.name ∧ resolve e.name = some s ∧
      (∀ t ∈ all, t.root = e.name → t = s) ∧ s.keys.Nodup ∧
      (e.name,s.params.length) ∈ methods ∧ s.params.length ≤ 13 ∧
      (∀ (i : Nat) p, s.params[i]? = some p → s.keys[i]? = some p.key ∧ p.key ∈ s.keys) ∧
      selects e.name s.keys = true ∧
      ∀ keys, selects e.name keys = true ↔ ∀ p ∈ s.params, p.key ∈ keys := by
  obtain ⟨s,inside,name,uniqueKeys,_,uniqueRoot⟩ := cert.lookup mem hit
  have found := resolve_iff.mpr ⟨inside,name⟩
  refine ⟨s,inside,name,found,uniqueRoot,uniqueKeys,?_,limit _ inside,
    fun _ _ pos => position pos,?_,fun _ => selects_iff found⟩
  · exact List.mem_map.mpr ⟨s,inside,by rw [name]⟩
  · rw [selects,found]; exact canonical s

theorem noFields : selects root [] = true ↔ root ∈ ofArity 0 := by
  simp only [selects,Option.any_eq_true,covers_nil,resolve_iff,arity_iff,List.length_eq_zero_iff]
  constructor
  · rintro ⟨s,⟨mem,name⟩,eq⟩
    exact ⟨s,mem,name,eq⟩
  · rintro ⟨s,mem,name,eq⟩
    exact ⟨s,⟨mem,name⟩,eq⟩

/-- Even a repeated selection of the right length cannot stand in for
the missing minimum-share field. A permutation of all names works. -/
theorem liquidity :
    selects "dlmm.dlmm_pool.add_position_liquidity"
      ["min_shares_out","base_amount","quote_amount","bin_id","position_id"] = true ∧
    selects "dlmm.dlmm_pool.add_position_liquidity"
      ["position_id","bin_id","base_amount","quote_amount","base_amount"] = false := by
  decide +kernel

theorem registration :
    selects "bridge.sccp_bridge.register_bridge_asset"
      ["asset_key","asset","home_domain","decimals"] = true ∧
    selects "bridge.sccp_bridge.register_bridge_asset"
      ["asset_key","asset","decimals"] = false := by
  decide +kernel

theorem sale :
    selects "launchpad.sale_factory.create_token_sale"
      ["sale","owning_domain","sale_asset","payment_asset","treasury","initial_supply",
       "claim_inventory","seed_inventory","unit_price","soft_cap","hard_cap",
       "claim_start_slot","claim_end_slot"] = true ∧
    selects "launchpad.sale_factory.create_token_sale"
      ["sale","sale_asset","payment_asset","treasury","initial_supply","claim_inventory",
       "seed_inventory","unit_price","soft_cap","hard_cap","claim_start_slot","claim_end_slot"]
      = false := by
  decide +kernel

theorem tick :
    selects "dlmm_hooks.hook_manager.native_twamm_tick" [] = true ∧
    selects "dlmm_hooks.hook_manager.schedule_twamm" [] = false := by
  decide +kernel

/-- A single executable cross-check of totals, uniqueness, field kinds,
arity distribution and the precise extreme cases. -/
def check :=
  decide (all.length = 87 ∧ slots.length = 196 ∧ (all.map Signature.root).Nodup) &&
  all.all (fun s => decide (s.keys.Nodup ∧ s.params.length ≤ 13)) &&
  decide ([.quantity,.decimal,.integer,.account,.asset,.domain,.name].map byKind =
    [68,3,55,7,7,1,55]) &&
  decide ((List.range 14).map (fun n => (ofArity n).length) = [3,34,29,6,8,1,1,2,2,0,0,0,0,1]) &&
  decide (ofArity 0 = ["dlmm_hooks.hook_manager.native_twamm_tick",
    "escrow.conditional_escrow.native_by_call_settle","perps.perps_engine.native_lifecycle_tick"]) &&
  decide (ofArity 13 = ["launchpad.sale_factory.create_token_sale"])

theorem checked : check = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨writerCount,slotCount,roots⟩,fun s mem =>
    ⟨distinct s mem,limit s mem⟩⟩,?_⟩,arities⟩,empty⟩,largest⟩
  simp [kinds]

end SoraSwap.CodeC10WriterInventory

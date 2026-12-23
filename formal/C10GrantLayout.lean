/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantRecord
import SoraSwap.GrantWallet
import SoraSwap.KeyedAssetChecks

/-! Tie the wallet carried by an original to the native permission key.
The numeric layout uses abstract names for definition identifiers. Check
the independently indexed physical definition and account for each key. -/
namespace GrantLayout
open SoraSwap
open GrantRecord (Env)
open StateRoot (Bytes)
open PurposeContract (Data)
open Ledger (Asset Op)
open KeyedAssets (Registry)
open EventIdentity (Index)
open GrantWallet (touched)
open SignerTimeline (Population)
open EffectAudit (batches)
open SignerAudit (inputs)

variable {n : Nat} {pop : Population}

open QuantityLifecycle (aid definition)
open I105Radix (digits number)

/-- The native Lean ledger uses naturals for names. Use the big-endian
value of the sixteen identifier bytes. The compact length bytes must
also match, including for identifiers with leading zeroes. -/
def name (raw : Bytes) : Iroha.AssetDefId := ⟨number (aid raw)⟩

def recover (d : Iroha.AssetDefId) : Bytes :=
  definition ((digits 256 16 d.id).map Nat.toUInt8)

def pinned (env : Env n) (keys : Registry n) (a : Asset) :=
  let raw := keys.definition a
  decide (definition (aid raw) = raw ∧ env.layout.id a = name raw)

theorem inverse {raw : Bytes} (ok : definition (aid raw) = raw) :
    recover (name raw) = raw := by
  have good : ∀ d ∈ (aid raw).map UInt8.toNat, d < 256 := by
    intro d mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    exact c.toNat_lt
  have eq := I105Radix.digits_value (by decide) good
  rw [List.length_map,show (aid raw).length = 16 by simp [aid]] at eq
  simp [recover,name,number,eq,List.map_map,Function.comp_def,ok]

theorem asset {env : Env n} {keys : Registry n} {a : Asset}
    (ok : pinned env keys a = true) :
    env.layout.id a = name (keys.definition a) ∧ recover (env.layout.id a) = keys.definition a := by
  obtain ⟨canonical,bound⟩ := of_decide_eq_true ok
  exact ⟨bound,by rw [bound,inverse canonical]⟩

theorem sameAsset {left right : Bytes}
    (one : definition (aid left) = left) (two : definition (aid right) = right) :
    name left = name right ↔ left = right := by
  constructor
  · intro eq
    exact (inverse one).symm.trans ((congrArg recover eq).trans (inverse two))
  · exact congrArg name

def globalPolicy (key raw : Bytes) :=
  (KeyedDefinition.read key raw).any fun v => decide (v.stable[7]? = some [0,0,0,0])

theorem globalField {key raw : Bytes} (ok : globalPolicy key raw = true) :
    ∃ label description alias spec policy logo metadata domain owner total privacy,
      raw = KeyedDefinition.pack [key,label,description,alias,spec,policy,logo,metadata,
        [0,0,0,0],domain,owner,total,privacy] := by
  simp only [globalPolicy,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨v,dec,field⟩ := ok
  obtain ⟨label,desc,alias,spec,pol,logo,metadata,scope,dom,owner,total,privacy,eq,stable,_⟩ :=
    KeyedDefinition.checked dec
  have scopeEq : scope = [0,0,0,0] := by simpa [stable] using field
  exact ⟨label,desc,alias,spec,pol,logo,metadata,dom,owner,total,privacy,by rw [← scopeEq,eq]⟩

def inventory (env : Env n) (c : Data pop n) (a : Asset) :=
  let key := c.r.keys.definition a
  let old := c.e.tables.initial.assets.image key
  let new := c.e.tables.final.assets.image key
  pinned env c.r.keys a && decide (c.d.definition key = some a) &&
    old.all (globalPolicy key) && new.any (globalPolicy key)

structure Covered (env : Env n) (c : Data pop n) (a : Asset) : Prop where
  identity : env.layout.id a = name (c.r.keys.definition a)
  physical : recover (env.layout.id a) = c.r.keys.definition a
  indexed : c.d.definition (c.r.keys.definition a) = some a
  initial : ∀ raw, c.e.tables.initial.assets.image (c.r.keys.definition a) = some raw →
    globalPolicy (c.r.keys.definition a) raw = true
  final : ∃ raw, c.e.tables.final.assets.image (c.r.keys.definition a) = some raw ∧
    globalPolicy (c.r.keys.definition a) raw = true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem samples :
    name QuantityVectors.key = ⟨0x22222222222242228222222222222222⟩ ∧
    recover (name QuantityVectors.key) = QuantityVectors.key ∧
    name (definition (List.replicate 15 0 ++ [7])) = ⟨7⟩ ∧
    recover ⟨7⟩ = definition (List.replicate 15 0 ++ [7]) ∧
    globalPolicy KeyedAssetChecks.id KeyedAssetChecks.globalDef = true ∧
    globalPolicy KeyedAssetChecks.id KeyedAssetChecks.restricted = false := by decide +kernel

def check (env : Env n) (keys : Registry n) (d : Index n) (a : Asset) (i : Fin n) :=
  let k := env.layout.key a i
  let wallet := keys.wallet a i
  pinned env keys a && (GrantWallet.read (keys.definition a) wallet).any fun id =>
    decide (k.account = env.enc.name id ∧ k.scope = .global ∧
      d.definition (keys.definition a) = some a ∧ d.wallet wallet = some (a,i))

def audit (env : Env n) (c : Data pop n) :=
  (batches c.s (inputs c.xs)).all fun call =>
    call.inv.ops.all fun o => inventory env c o.asset && (touched o).all (check env c.r.keys c.d o.asset)

structure Bound (env : Env n) (keys : Registry n) (d : Index n) (a : Asset) (i : Fin n)
    (id : Bytes) : Prop where
  canonical : I105.Projection.valid id = true
  encoded : GrantWallet.global id (keys.definition a) = keys.wallet a i
  account : (env.layout.key a i).account = env.enc.name id
  scope : (env.layout.key a i).scope = .global
  definition : (env.layout.key a i).definition = env.layout.id a
  asset : d.definition (keys.definition a) = some a
  physical : recover (env.layout.key a i).definition = keys.definition a
  slot : d.wallet (keys.wallet a i) = some (a,i)

variable {env : Env n} {keys : Registry n} {d : Index n} {a b : Asset} {i j : Fin n}
  {c : Data pop n} {id other : Bytes} {call : MultiSigner.Call n} {o : Op n} {k : Nat}

theorem bound (ok : check env keys d a i = true) :
    ∃ id, Bound env keys d a i id := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pin,x,read,account,scope,asset,slot⟩ := ok
  obtain ⟨valid,_,bytes⟩ := GrantWallet.exact.mp read
  exact ⟨x,valid,bytes,account,scope,env.layout.definition a i,asset,
    by rw [env.layout.definition]; exact (GrantLayout.asset pin).2,slot⟩

theorem covered (yes : inventory env c a = true) : Covered env c a := by
  simp only [inventory,Bool.and_eq_true,decide_eq_true_eq,Option.all_eq_true,
    Option.any_eq_true] at yes
  obtain ⟨⟨⟨pin,index⟩,old⟩,last⟩ := yes
  exact ⟨(asset pin).1,(asset pin).2,index,old,last⟩

theorem atAsset (ok : audit env c = true)
    (atCall : (batches c.s (inputs c.xs))[k]? = some call) (mem : o ∈ call.inv.ops) :
    Covered env c o.asset := by
  simp only [audit,List.all_eq_true,Bool.and_eq_true] at ok
  exact covered (ok call (List.mem_of_getElem? atCall) o mem).1

theorem atOp (ok : audit env c = true)
    (atCall : (batches c.s (inputs c.xs))[k]? = some call) (mem : o ∈ call.inv.ops)
    (hit : i ∈ touched o) :
    ∃ id, Bound env c.r.keys c.d o.asset i id := by
  simp only [audit,List.all_eq_true,Bool.and_eq_true] at ok
  exact bound ((ok call (List.mem_of_getElem? atCall) o mem).2 i hit)

theorem unique (one : Bound env keys d a i id) (two : Bound env keys d b j other) :
    keys.wallet a i = keys.wallet b j ↔ env.layout.key a i = env.layout.key b j := by
  constructor
  · intro eq
    have same := one.slot
    rw [eq,two.slot] at same
    cases Option.some.inj same
    rfl
  · intro eq
    obtain ⟨rfl,rfl⟩ := (env.layout.sameKey a b i j).mp eq
    rfl

theorem signer (one : Bound env keys d a i id) {key : SigningBoundary.Seed}
    (owns : (env.layout.key a i).account = NativeOwnerRules.owner env.enc key) :
    id = AccountHeader.identifier key.val :=
  env.enc.injective one.canonical (I105.ed_valid key.val) (one.account.symm.trans owns)

end GrantLayout

open Lean in
run_elab do
  for name in #[
      `GrantLayout.inverse,
      `GrantLayout.asset,
      `GrantLayout.sameAsset,
      `GrantLayout.globalField,
      `GrantLayout.samples,
      `GrantLayout.bound,
      `GrantLayout.covered,
      `GrantLayout.atAsset,
      `GrantLayout.atOp,
      `GrantLayout.unique,
      `GrantLayout.signer] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

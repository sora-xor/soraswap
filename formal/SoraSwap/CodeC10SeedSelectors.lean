/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedRelease
import SoraSwap.CodeC10DeliverySchema
import SoraSwap.CodeC10Selectors

/-! Check the executor and the two selected pool entrypoints in the actual
CNTR. The source roles and nested bindings come from the release certificate.
Instance declarations do not establish active grants at a deployed address. -/
namespace SoraSwap.CodeC10SeedSelectors
open CodeImage (File Root header)
open CodeC10Selectors (Row Table decode expected InstanceScope instanceBytes)
open CodeC10SeedRelease (account seed)
open CodeC10ArgumentCatalog (directoryRows field matchesBytes)
open CodeC10DeliverySchema (Kind)
open CodeSeedBlocks (Action owner)
open CodeSeedGate (access)
open CompactField (pack vector)
open ClientEcho (utf8)
open NoritoChecksum (Bytes little)

def order : List Action := [.initSeed,.subject,.permission,.main,.pause,.config,.count,.state,.seed]

def executorRow (a : Action) : Row :=
  ⟨owner,a.name,4 * CodeC10SeedProgram.entry (.root a),
    if a = .initSeed then .hajimari else if (access a).1 then .kotoage else .view,
    expected (access a).2⟩

def executor : Table :=
  ⟨"LaunchpadLiquidityExecutor",["Admin","AssetOps"],order.map executorRow⟩

def subject : Row :=
  ⟨"dlmm.dlmm_pool",account.method,account.address,.view,.anyone⟩

def deposit : Row :=
  ⟨"dlmm.dlmm_pool",seed.method,seed.address,.kotoage,.permission "AssetOps"⟩

/-- Also reject any other selector sharing a selected name or byte PC. -/
def child (t : Table) :=
  t.seiyaku == "DlmmPool" && t.permissions == ["Admin","AssetOps"] &&
    decide (t.rows[account.ordinal]? = some subject ∧ t.rows[seed.ordinal]? = some deposit ∧
      (t.rows.filter fun r => r.selector == account.method || r.selector == seed.method ||
        r.pc == account.address || r.pc == seed.address) = [subject,deposit])

def parameters : Action → List (String × String × Nat)
  | .initSeed => [("pool_contract","bytes",13),("base_asset","AssetDefinitionId",8),
      ("quote_asset","AssetDefinitionId",8),("sale_factory_account","AccountId",7),
      ("guardian","AccountId",7)]
  | .permission => [("transfer_permission","Json",5),("enabled","bool",3)]
  | .pause => [("paused","int",0)]
  | .seed => [("amount_in","quantity",2),("min_out","quantity",2)]
  | _ => []

def returns : Action → List Kind
  | .subject => [.account]
  | .config => [.blob,.asset,.asset,.account,.account,.account,.account,.integer]
  | .state => [.integer,.quantity,.quantity,.quantity,.integer]
  | .main | .count => [.integer]
  | .seed => [.quantity]
  | _ => []

/-- Printed types and the V1 schema are separate fields. The empty return
list denotes the explicitly encoded unit type. -/
def fields (a : Action) : List Bytes :=
  let ps := parameters a
  let ks := returns a
  [vector (ps.map fun p => pack (pack (utf8 p.1)) ++ pack (pack (utf8 p.2.1))),
   if ps.isEmpty then [0] else 1 :: pack (pack (vector (ps.map fun p => EntrySchema.leaf p.1 p.2.2))),
   CodeC10DeliverySchema.label ks,
   if ks.isEmpty then 1 :: pack (pack (vector [little 4 6])) else CodeC10DeliverySchema.schema ks]

def signature (rows : List CodeC10Header.Header) (i : Nat) (r : Row) (a : Action) :=
  rows[i]?.any fun v => CodeC10Header.entry v == some (r.selector,r.pc) &&
    (fields a).zipIdx.all fun p => (field v (p.2+2)).any fun b => matchesBytes b p.1

def signatures (file pool : File) :=
  ((directoryRows file 8).any fun rows => order.zipIdx.all fun p =>
    signature rows p.2 (executorRow p.1) p.1) &&
  ((directoryRows pool 8).any fun rows =>
    signature rows account.ordinal subject .subject && signature rows seed.ordinal deposit .seed) &&
  CodeC10Literals.callable pool ⟨account.address/4,16,0,1⟩ [] [[5,7]] &&
  CodeC10Literals.callable pool ⟨seed.address/4,128,2,1⟩ [[5,2],[5,2]] [[5,2]]

def check (file pool : File) :=
  decide (decode file.owner (header file) = some executor) &&
    (decode pool.owner (header pool)).any child && signatures file pool

structure Verified (file pool : File) (entries : List AssetAccess.Entry) (roots : List Root) : Prop where
  release : CodeC10SeedRelease.Verified file pool entries roots
  parent : decode file.owner (header file) = some executor
  imports : ∃ t, decode pool.owner (header pool) = some t ∧ child t = true
  admin : InstanceScope (header file) "Admin"
  executorAssetOps : InstanceScope (header file) "AssetOps"
  poolAssetOps : InstanceScope (header pool) "AssetOps"
  schemas : signatures file pool = true

theorem verified {file pool : File} {entries : List AssetAccess.Entry} {roots : List Root}
    (release : CodeC10SeedRelease.Verified file pool entries roots)
    (ok : check file pool = true) : Verified file pool entries roots := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨parent,t,read,selected⟩,schemas⟩ := ok
  have perms := selected
  simp only [child,Bool.and_eq_true,beq_iff_eq] at perms
  exact ⟨release,parent,⟨t,read,selected⟩,instanceBytes parent (by decide +kernel),
    instanceBytes parent (by decide +kernel),instanceBytes read (by rw [perms.1.2]; simp),schemas⟩

end SoraSwap.CodeC10SeedSelectors

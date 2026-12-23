/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xAuditResults
import SoraSwap.WriterExample
import SoraSwap.N3xKeyExamples

/-! Exercise all eleven n3x source sites in one three-request history.
    The repository generator supplies the current public paths. -/
namespace SoraSwap.N3xWriter
open AssetBindings (all)
open AssetPath (Rule Site)
open N3xAuditExamples (routes approval policy history issued invoke plan)
open N3xIntent (Route)
open N3xContinuityExamples (hub)
open N3xIntentExamples (opening units)
open MultiSigner (journal)
open WriterCertified (Evidence)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

def sites (r : Route) : List Site :=
  let move := fun i => AssetPath.Site.mk [r.name] i .transfer
  match r with
  | .deposit => [move 0,move 1,move 2,⟨[r.name],3,.mint⟩]
  | .burn => [⟨[r.name],0,.burn⟩,move 1,move 2,move 3]
  | .claim => [move 0,move 1,move 2]

def word (t : AssetIntent.Ticket) : List Site :=
  ((N3xIntent.route t.signature.root).map sites).getD []

def present (table : List Rule) :=
  routes.all fun r => table.any fun rule => decide (rule.entry.name = r.name) &&
    AssetPath.accepts id rule.entry.name rule.body (sites r)

def model (entries : List AssetAccess.Entry) (table : List Rule) : WriterAmounts.Model 3 :=
  ⟨entries,table,all,word,fun _ => SwapContinuityExamples.before,hub.quote⟩

theorem compiled (r : Route) :
    AssetPermit.compile policy.network policy.users AssetSignatures.all policy.resolve (approval r) =
      some (plan r).ops := by
  exact AssetPermit.compile_iff.mpr ⟨(issued r).valid,(issued r).issued⟩

theorem priced :
    policy.approvals.all (N3xIntent.review policy.network policy.users AssetSignatures.all
      policy.resolve hub.quote) = true := by
  change (routes.map approval).all _ = true
  rw [List.all_eq_true]
  intro a mem
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  simp only [N3xIntent.review,compiled]
  cases r <;> rfl

def operations : Route → List (Ledger.Op 3)
  | .deposit => [⟨10,.transfer 0 1 (units 10)⟩,⟨11,.transfer 0 1 (units 10)⟩,
                 ⟨12,.transfer 0 1 (units 20)⟩,⟨13,.mint 0 (units 36)⟩]
  | .burn => [⟨13,.burn 0 (units 36)⟩,⟨10,.transfer 1 0 (units 9)⟩,
              ⟨11,.transfer 1 0 (units 9)⟩,⟨12,.transfer 1 0 (units 17)⟩]
  | .claim => [⟨10,.transfer 1 2 (units 1)⟩,⟨11,.transfer 1 2 (units 1)⟩,
               ⟨12,.transfer 1 2 (units 3)⟩]

theorem exactOps (r : Route) : (plan r).ops = operations r := by
  cases r <;> rfl

private def direct (r : Route) (i : Nat) (src : AssetPrincipal.Source) :=
  match src with
  | .signer => some (AssetOperands.Operand.account (0 : Fin 3))
  | other => AssetPrincipal.read policy.resolve (approval r).ticket i other

theorem aligned (r : Route) :
    AssetAlignment.align all policy.resolve (approval r).ticket (sites r) (plan r).ops = true := by
  have who : ((approval r).ticket.fields "authority").bind policy.resolve.account = some 0 := by
    rw [(issued r).valid.authority]
    rfl
  have signer (i : Nat) :
      AssetPrincipal.read policy.resolve (approval r).ticket i = direct r i := by
    funext src
    cases src <;> try rfl
    simp only [direct,AssetPrincipal.read,who,Option.map_some]
  rw [exactOps]
  cases r <;> simp only [AssetAlignment.align,sites,operations,AssetAlignment.alignFrom,
    AssetOperands.check,AssetOperands.accountCheck,AssetPrincipal.check,signer,who] <;> decide +kernel

theorem reviewed {table : List Rule} (hit : present table = true) :
    policy.approvals.all (AssetAlignment.review policy.network policy.users AssetSignatures.all
      policy.resolve table all word) = true := by
  change (routes.map approval).all _ = true
  rw [List.all_eq_true]
  intro a mem
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mem
  have name : (approval r).ticket.signature.root = r.name := by cases r <;> rfl
  have onPath : word (approval r).ticket = sites r := by
    rw [word,name,N3xIntent.named]; rfl
  simp only [AssetAlignment.review,compiled,onPath,name]
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp hit _ inside,aligned r⟩

def rows (r : Route) : List (MultiSigner.Row 3) :=
  (operations r).map (MultiSigner.Row.mk (invoke r).tag (invoke r).inv.entry)

theorem historyRows :
    journal opening history = rows .deposit ++ rows .burn ++ rows .claim ∧
    (journal opening history).length = 11 := by
  have bs : EffectAudit.batches opening (SignerAudit.inputs history) =
      [invoke .deposit,invoke .burn,invoke .claim] := rfl
  have perRoute (r : Route) : (invoke r).inv.ops = operations r := exactOps r
  rw [WriterReceipt.flatten,bs]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,perRoute,List.append_assoc,rows]
  exact ⟨True.intro,rfl⟩

def Witness (entries : List AssetAccess.Entry) (table : List Rule) : Prop :=
  journal opening history = rows .deposit ++ rows .burn ++ rows .claim ∧
  (journal opening history).length = 11 ∧
    ∀ before row after, journal opening history = before ++ row :: after →
      Evidence policy (model entries table) opening history before row after

theorem certified {entries : List AssetAccess.Entry} {table : List Rule}
    (certificate : WriterCertified.Checked entries table all) (hit : present table = true) :
    Witness entries table := by
  exact ⟨historyRows.1,historyRows.2,certificate policy word (fun _ => SwapContinuityExamples.before)
    hub.quote opening history (reviewed hit) rfl priced N3xKeyExamples.coherent N3xKeyExamples.checked
    (fun _ => rfl)⟩

end SoraSwap.N3xWriter

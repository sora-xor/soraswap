/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteControl

/-!
Require an actual router in the checked files and a unique source role
for each recovered public root. The roles constrain the modeled source
policy. Enforcement of the declared roles belongs to the admitting host.
-/
namespace SoraSwap.CodeRouteBundle
open CodePolicy (Loaded)
open CodeTargets (Hash Directory)
open AssetAccess (Entry Role)

def roles : List (String × Bool × Role) := [
  ("quote_direct",false,.anyone),("select_best_quote",false,.anyone),
  ("swap_history_head",false,.anyone),("mirror_swap_history",false,.anyone),
  ("route_swap",true,.assetOps),("route_exact_in_base",true,.assetOps),
  ("route_exact_in_quote",true,.assetOps),("set_paused",true,.admin),
  ("set_nested_transfer_permission",true,.admin)]

def matchesRole (bundle : List Entry) (r : String × Bool × Role) :=
  ((bundle.filter fun x => x.name == CodeSwap.owner ++ "." ++ r.1).map
    fun x => (x.mutable,x.role)) = [r.2]

instance (bundle : List Entry) (r : String × Bool × Role) : Decidable (matchesRole bundle r) := by
  unfold matchesRole; infer_instance

structure Checked (x : Loaded) (hash : Hash) (dir : Directory) : Prop where
  routes : CodeRouteTable.Checked x hash dir
  history : CodeRouteRecord.Checked x.file
  mirrors : CodeRouteMirror.Checked x
  controls : CodeRouteControl.Checked x hash dir

structure Bundle (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory) :
    Prop where
  present : ∃ x ∈ files, Checked x hash dir
  all : ∀ x ∈ files, x.file.owner = CodeSwap.owner → Checked x hash dir
  access : ∀ r ∈ roles, matchesRole bundle r

theorem verified {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}
    (routes : CodeRouteTable.All files hash dir) (records : CodeRouteRecord.All files)
    (mirrors : CodeRouteMirror.All files) (controls : CodeRouteControl.All files hash dir)
    (policy : roles.all (fun r => decide (matchesRole bundle r)) = true) :
    Bundle files bundle hash dir := by
  have all : ∀ x ∈ files, x.file.owner = CodeSwap.owner → Checked x hash dir :=
    fun x h owner => ⟨routes.2 x h owner,records x h owner,mirrors x h owner,controls x h owner⟩
  obtain ⟨x,mem,name⟩ := routes.1
  exact ⟨⟨x,mem,all x mem name⟩,all,fun r h => of_decide_eq_true (List.all_eq_true.mp policy r h)⟩

end SoraSwap.CodeRouteBundle

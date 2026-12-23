/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteControlMachine
import SoraSwap.CodeRouteMirror

/-!
Bind the router permission names, account paths and administration
controls to the callable table. Resolve the read of the pool execution
account under the same child digest and ordinal checks as the swaps.
-/
namespace SoraSwap.CodeRouteControl
open CodeImage (File)
open CodeRouteRecord (callable)
open CodeTargets (Hash Directory resolve)
open CodePolicy (Loaded)

def assertOwner : Program := .branch .owner .unit (.abort 10)
def select : Program := .branch .best (.returned 0) (.returned 1)

def permission : Program :=
  let change := Program.branch .enabled (.permission 1956 true .unit) (.permission 1982 false .unit)
  .ownerCall 1903 (.branch .present
    (.branch .permission (.grantee 1944 change) (.abort 16)) (.abort 16))

def pause : Program :=
  let write := Program.pause 2036 .unit
  let gate := Program.branch .one
    (.branch .owner write (.branch .guardian write (.abort 11))) (.ownerCall 2081 write)
  .branch .zero gate (.branch .one gate (.abort 13))

def signatures (f : File) :=
  callable f owner [] [[6]] &&
  callable f best [[5,2],[5,2]] [[5,2]] &&
  callable f nested [[5,5],[5,3]] [[6]] &&
  callable f toggle [[5,0]] [[6]]

def literals (f : File) :=
  CodeData.mapName f 55 "name" ∧ CodeData.mapName f 56 "CanTransferAsset" ∧
  CodeData.mapName f 58 "invalid" ∧
  CodeRouteRecord.typed f ⟨0,"RouterOwner",none,1,.account⟩ ∧
  CodeRouteRecord.typed f ⟨11,"RouterGuardian",none,1,.account⟩ ∧
  CodeRouteTable.typed f (12,"RouterPaused",5,0) ∧ CodeRouteTable.typed f (18,"PoolContract",17,6) ∧
  CodeQuoteLiterals.numeric f 6 ⟨.integer,0,0⟩ ∧ CodeQuoteLiterals.numeric f 9 ⟨.integer,1,0⟩ ∧
  CodeRouteMirror.errorLiteral f

instance (f : File) : Decidable (literals f) := by
  unfold literals; infer_instance

def check (f : File) :=
  signatures f && decide (literals f ∧ extract f owner = some assertOwner ∧
    extract f best = some select ∧ extract f nested = some permission ∧ extract f toggle = some pause)

def methods := [("select_best_quote",best,0),("set_nested_transfer_permission",nested,16),
  ("set_paused",toggle,0)]

def named (x : Loaded) (m : String × CodeQuoteIR.Shape × Nat) :=
  x.directory.any fun r => r.method == m.1 && r.address == 4 * m.2.1.root && r.mask == m.2.2

def target := "dlmm.dlmm_pool.execution_account"

def scan (dir : Directory) (x : Loaded) :=
  x.file.owner != CodeSwap.owner ||
    check x.file && methods.all (named x) && CodeRouteTable.linked dir x 1944 57 0 80 target

structure Verified (f : File) : Prop where
  roles : signatures f = true
  constants : literals f
  checkOwner : extract f owner = some assertOwner
  compare : extract f best = some select
  permissionCall : extract f nested = some permission
  setPaused : extract f toggle = some pause

structure Checked (x : Loaded) (hash : Hash) (dir : Directory) : Prop extends Verified x.file where
  roots : ∀ m ∈ methods, named x m = true
  child : resolve hash dir x.file 1944 = some target

def All (files : List Loaded) (hash : Hash) (dir : Directory) :=
  ∀ x ∈ files, x.file.owner = CodeSwap.owner → Checked x hash dir

theorem verified {files : List Loaded} {hash : Hash} {dir : Directory}
    {bundle : List AssetAccess.Entry} {rs : CodePhysical.Index} {counts : List Nat}
    (physical : CodePhysical.Result files bundle hash dir rs counts)
    (ok : files.all (scan dir) = true) : All files hash dir := by
  intro x mem router
  have h := List.all_eq_true.mp ok x mem
  simp only [scan,check,router,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨roles,fields,first,second,third,fourth⟩,roots⟩,child⟩ := h
  exact ⟨⟨roles,fields,first,second,third,fourth⟩,roots,CodeRouteTable.linked_target physical mem child⟩

theorem errorNames :
    [10,11,13,16].map (fun i => CodeRouteMirror.errors[i-1]?) =
    [some "RouterOwnerMismatch",some "RouterGuardianMismatch",some "InvalidPaused",
      some "InvalidTransferPermission"] := by decide +kernel

end SoraSwap.CodeRouteControl

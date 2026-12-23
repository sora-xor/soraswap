/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteRecordMachine
import SoraSwap.CodeSwap
import SoraSwap.Privacy

/-!
Bind record_swap_history to the retained router's typed storage, increment
literal, event declaration, callable convention and complete host trace.
The interpretation below concerns successful host calls, assuming faithful
KSV encodings, disjoint state paths, fresh memory and exact arithmetic.
-/
namespace SoraSwap.CodeRouteRecord
open CodePolicy (Loaded)
open CodeImage (File)
open CodeQuoteLiterals (numeric)

def fields : List CodeData.Field := [
  ⟨19,"SwapHistoryHead",none,5,.integer⟩,
  ⟨21,"SwapHistoryTrader",some 5,1,.account⟩,
  ⟨22,"SwapHistoryInputIsBase",some 5,5,.integer⟩,
  ⟨23,"SwapHistoryAmountIn",some 5,24,.quantity⟩,
  ⟨25,"SwapHistoryAmountOut",some 5,24,.quantity⟩,
  ⟨26,"SwapHistoryMinOut",some 5,24,.quantity⟩,
  ⟨27,"SwapHistorySlot",some 5,5,.integer⟩]

def layout (a : CodeData.Field) : StateLayout.Field :=
  ⟨a.name,a.key.map (fun _ => .integer),.scalar a.ty⟩

def typed (f : File) (a : CodeData.Field) :=
  layout a ∈ StateLayout.fields f.owner ∧
  CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty) ∧
  match a.key with
  | none => CodeBinding.stateKey f a.index = some a.name
  | some k => CodeOrigin.schema f k 0 ∧ CodeData.mapName f a.index a.name

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  cases a.key <;> infer_instance

def check (f : File) :=
  fields.all (fun a => decide (typed f a)) &&
    decide (numeric f 9 ⟨.integer,1,0⟩) && decide (CodeBinding.scalar f 3 = some 1) &&
    recordABI f && declared f && decide (extract f = some expected)

def scan (x : Loaded) := x.file.owner != CodeSwap.owner || check x.file

structure Checked (f : File) : Prop where
  paths : ∀ a ∈ fields, typed f a
  increment : numeric f 9 ⟨.integer,1,0⟩
  count : CodeBinding.scalar f 3 = some 1
  signature : recordABI f = true
  event : declared f = true
  trace : extract f = some expected

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeSwap.owner → Checked x.file

theorem checked {f : File} (ok : check f = true) : Checked f := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem verified {files : List Loaded} (ok : files.all scan = true) : All files := by
  intro x mem router
  have h := List.all_eq_true.mp ok x mem
  simp only [scan,router,bne_self_eq_false,Bool.false_or] at h
  exact checked h

end SoraSwap.CodeRouteRecord

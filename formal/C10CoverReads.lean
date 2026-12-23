/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverFunding

/-! Recover the public operands of the cover event. Only the settlement
asset is loaded by this selection window. Other account scalars have the
default view of the synthetic machine. -/
namespace CoverPayment
open SoraSwap
open GuestCover (observation senderId)
open CodeC10HostFrame (Word)
open CodeC10PrincipalChecks (user coin)
open CodeC10Literals (count start stateKey schema)
open CodeC10Header (part)
set_option Elab.async false

private def source : String → String
  | "source" | "context::authority()" => Identifier.text 369 senderId
  | "destination" => Identifier.text 369 (user 18)
  | "amount" => "0.25"
  | "CoverSettlementAsset" => Identifier.text 369 coin
  | _ => "0"

private theorem file : observation.image.file = raw11 := by
  have input (j : CodeC10GuestCalls.Invocation)
      (ok : CodeC10ArgumentBrowser.launch GuestCover.seed (some GuestCover.record) = some j) :
      j.image.file = raw11 := by
    obtain ⟨_,_,_,_,rfl,_⟩ := (CodeC10ArgumentBrowser.started ok).frame
    rfl
  exact (show observation.image.file = GuestCover.guest.image.file from rfl).trans
    (input GuestCover.guest GuestCover.launched)

private theorem scalarNames : AssetBindings.scalars.all (fun d =>
    if d.1.1 = raw11.owner then
      match d.2 with
      | .account => decide (source d.1.2 = "0")
      | .asset => decide (d.1.2 = "CoverSettlementAsset")
      | _ => true
    else true) = true := by decide +kernel

private def nameAt (i : Nat) :=
  let n := part raw11.raw (CodeC10Literals.body raw11 i) 1
  (CodeC10Header.chars n (part raw11.raw (CodeC10Literals.body raw11 i + 1) n)).map String.ofList

-- Project just the name or the tag from a validated descriptor. Check
-- uniqueness against the entire literal directory, including aliases.
private theorem keySlot {k} (h : stateKey raw11 k "CoverSettlementAsset") : k = 45 := by
  have unique : ((List.range (count raw11)).filter fun i =>
      decide (nameAt i = some "CoverSettlementAsset")) = [45] := by decide +kernel
  have mem := List.mem_range.mpr (show k < count raw11 from h.1.1.2.1)
  exact List.mem_singleton.mp (unique ▸ List.mem_filter.mpr ⟨mem,decide_eq_true h.2.2.2.2⟩)

private theorem assetSlot {s} (h : schema raw11 s 8) : s = 46 := by
  have unique : ((List.range (count raw11)).filter fun i =>
      decide (part raw11.raw (CodeC10Literals.body raw11 i + 15) 1 = 8)) = [46] := by decide +kernel
  have mem := List.mem_range.mpr (show s < count raw11 from h.1.1.2.1)
  exact List.mem_singleton.mp (unique ▸ List.mem_filter.mpr ⟨mem,decide_eq_true h.2.2.2⟩)

private def literal (i : Nat) := BitVec.ofNat 64 (start raw11 i - 48)

private theorem accountSlot {s} (h : schema raw11 s 7) : literal s ≠ 24560 := by
  have unique : ((List.range (count raw11)).filter fun i =>
      decide (literal i = 24560)) = [46] := by decide +kernel
  have mem := List.mem_range.mpr (show s < count raw11 from h.1.1.2.1)
  intro eq
  have atSlot : s = 46 :=
    List.mem_singleton.mp (unique ▸ List.mem_filter.mpr ⟨mem,decide_eq_true eq⟩)
  subst s
  exact (by decide +kernel : part raw11.raw (CodeC10Literals.body raw11 46 + 15) 1 ≠ 7) h.2.2.2

private theorem storage (key : String) (k s : Nat)
    (valid : CodeC10Origin.Scalar raw11 key k s) :
    let a := observation.machine.a
    observation.machine.view (a.load (a.unpack (a.literal s) (a.read (a.literal k))) 8) =
      source key := by
  have ⟨name,kind⟩ := valid
  rcases kind with ⟨mem,account⟩ | ⟨mem,asset⟩
  · have zeroName : source key = "0" := of_decide_eq_true (List.all_eq_true.mp scalarNames _ mem)
    let a := observation.machine.a
    have zero : a.unpack (a.literal s) (a.read (a.literal k)) = 0 := by
      change (if literal s = 24560 ∧ a.read (a.literal k) = 0x120020 then 0x110200 else 0 : Word) = 0
      rw [ite_eq_right (fun h => accountSlot account h.1)]
    dsimp only
    rw [zero,zeroName]
    rfl
  · have keyName : key = "CoverSettlementAsset" := of_decide_eq_true
      (List.all_eq_true.mp scalarNames _ mem)
    subst key
    rw [keySlot name,assetSlot asset]
    rfl

theorem reads :
    ∃ src, CodeC10Recording.Reads observation.image.file observation.card observation.machine src ∧
      src "source" = Identifier.text 369 senderId ∧
      src "destination" = Identifier.text 369 (user 18) ∧
      src "amount" = "0.25" ∧ src "CoverSettlementAsset" = Identifier.text 369 coin := by
  refine ⟨source,?_,rfl,rfl,rfl,rfl⟩
  rw [file]
  refine ⟨rfl,rfl,storage,?_,?_⟩
  · intro pair mem
    change pair ∈ [("source",.reg 24),("destination",.reg 23),("amount",.reg 9)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  · rw [GuestCover.kind]
    intro h
    contradiction

end CoverPayment

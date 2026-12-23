/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedBinding

/-! Read a principal operand at its signed ABI position in the complete record. The account and asset conclusions explicitly retain the supplied directory. -/
namespace SoraSwap.MixedOperands

open IdSyntax (Profile)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetValues (Values)
open AssetOperands (Link)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open ArgumentOperands (Bound canonical)
open MixedBinding (Record linked)
open OperandEvidence (Evidence)

variable {n : Nat} {p : Profile} {chain : UInt16} {t : Ticket} {vs : Values} {c : Context}
  {d : Delivery c} {b : Binding} {op : Ledger.Op n} {ρ : Resolution n} {raw : Bytes}
  {slot key : String}

theorem account {a : Fin n} (proof : Bound d ρ t vs b op) (packet : Record p chain t vs raw)
    (member : (slot,.account a) ∈ AssetOperands.fields op) (link : Link t.signature b slot key) :
    ∃ i bs, I105.Projection.valid bs = true ∧
      Evidence ρ t vs key (.account a) i (.account (I105.Projection.render chain bs)) ∧
      (canonical t).lookup key = some (I105.Projection.render chain bs) ∧
      ρ.account (I105.Projection.render chain bs) = some a ∧
      (EntryRecord.restore raw).2[i]? = some (IdentifierFrame.envelope (.account bs)) ∧
      IdentifierFrame.parse p (IdentifierFrame.envelope (.account bs)) = some (.account bs) := by
  obtain ⟨i,v,row,ev,lookup,stored,checked,_⟩ := linked proof packet member link
  obtain ⟨id,ok,typed,txt,value,rfl,read⟩ :=
    checked.literal .account (by rw [ev.kind]; rfl)
  cases id with
  | account bs =>
    rw [← value] at ev
    rw [← txt] at lookup
    exact ⟨i,bs,ok,ev,lookup,ev.account.2.1,stored,read⟩
  | _ => contradiction

theorem asset {a : Ledger.Asset} (proof : Bound d ρ t vs b op) (packet : Record p chain t vs raw)
    (member : (slot,.asset a) ∈ AssetOperands.fields op) (link : Link t.signature b slot key) :
    ∃ i bs, AssetAddress.uuid bs ∧
      Evidence ρ t vs key (.asset a) i (.asset (AssetAddress.render bs)) ∧
      (canonical t).lookup key = some (AssetAddress.render bs) ∧
      ρ.asset (AssetAddress.render bs) = some a ∧
      (EntryRecord.restore raw).2[i]? = some (IdentifierFrame.envelope (.asset bs)) ∧
      IdentifierFrame.parse p (IdentifierFrame.envelope (.asset bs)) = some (.asset bs) := by
  obtain ⟨i,v,row,ev,lookup,stored,checked,_⟩ := linked proof packet member link
  obtain ⟨id,ok,typed,txt,value,rfl,read⟩ :=
    checked.literal .asset (by rw [ev.kind]; rfl)
  cases id with
  | asset bs =>
    rw [← value] at ev
    rw [← txt] at lookup
    exact ⟨i,bs,ok,ev,lookup,ev.asset.2.1,stored,read⟩
  | _ => contradiction

theorem quantity {q : Nat} (proof : Bound d ρ t vs b op) (packet : Record p chain t vs raw)
    (member : (slot,.quantity q) ∈ AssetOperands.fields op) (link : Link t.signature b slot key) :
    ∃ i x, Evidence ρ t vs key (.quantity q) i (.quantity q) ∧
      (EntryRecord.restore raw).2[i]? = some (NumericFrame.envelope x) ∧
      NumericFrame.parse (NumericFrame.envelope x) = some x ∧
      x.kind = .quantity ∧ (q : Int) = x.m * 10^(28 - x.scale) ∧ 0 ≤ x.m ∧ x.scale ≤ 28 := by
  obtain ⟨i,x,ev,_,parsed,units,positive,scale⟩ := proof.quantity member link
  obtain ⟨row,stored,checked⟩ := packet.encoded.content.atIndex _ _ _ ev.entry
  obtain ⟨y,valid,_,value,rfl,_⟩ := checked.scalar .quantity rfl
  have eq := NumericScalar.unique parsed.valid valid (parsed.decoded.trans value.symm)
  subst y
  exact ⟨i,x,ev,stored,parsed.checked,parsed.typed,units,positive,scale⟩

end SoraSwap.MixedOperands

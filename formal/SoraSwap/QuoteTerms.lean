/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadBinding

/-! For an estimated browser delivery, the gas and amount limits are
already checked. The fee encoder additionally requires canonical asset
addresses and decimal scales. The quoted terms omit the UI digit count. -/
namespace SoraSwap.QuoteTerms

open SignedCalls (Context)
open BrowserSubmission (Delivery)
open CallBudget (Charge)
open PayloadBinding (quote)
open PayloadCharge (terms)
open PayloadFee (rows)
open NoritoChecksum (Bytes)

def Canonical (c : Charge) :=
  (c.scale = 0 ∨ c.mantissa % 10 ≠ 0) ∧
    ∃ id, AssetAddress.uuid id ∧ AssetAddress.render id = c.asset

variable {c c' : Context} {d : Delivery c} {e : Delivery c'} {f g : Bytes}

def Valid (d : Delivery c) := ∀ x ∈ d.prep.stable.fee.charges, Canonical x

theorem charge (x : Charge) :
    (∃ raw, PayloadCharge.build (terms x) = some raw) ↔ Canonical x := by
  constructor
  · rintro ⟨raw,yes⟩
    obtain ⟨scale,id,got,_⟩ := PayloadCharge.canonical yes
    exact ⟨scale,id,AssetAddress.exact.mp got⟩
  · rintro ⟨scale,id,uuid,address⟩
    have got : AssetAddress.parse (terms x).asset = some id :=
      AssetAddress.exact.mpr ⟨uuid,address⟩
    refine ⟨PayloadFields.encode (PayloadCharge.fields (terms x) id),?_⟩
    rw [PayloadCharge.build,got,Option.map_some]
    exact ite_eq_left scale

private theorem charges (xs : List Charge) :
    (∃ raw, (xs.map terms).mapM PayloadCharge.build = some raw) ↔ ∀ x ∈ xs, Canonical x := by
  induction xs with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨[],rfl⟩⟩
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,List.forall_mem_cons,← charge,← ih]
    constructor
    · rintro ⟨_,yes⟩
      obtain ⟨row,first,rest⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨tail,more,_⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨⟨row,first⟩,⟨tail,more⟩⟩
    · rintro ⟨⟨row,first⟩,⟨tail,more⟩⟩
      exact ⟨row :: tail,by rw [first,more]; rfl⟩

theorem exact : (∃ f, quote d = some f) ↔ Valid d := by
  rw [← Option.isSome_iff_exists,quote,PayloadFee.build,Option.isSome_map,Option.isSome_iff_exists]
  exact charges _

theorem rejected : quote d = none ↔ ∃ x ∈ d.prep.stable.fee.charges, ¬ Canonical x := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists,exact,Valid]
  simp

private theorem budget (d : Delivery c) :
    d.prep.stable.gas ≤ CallBudget.cap ∧
      CallBudget.SafeQuote d.prep.stable.gas d.prep.stable.fee := by
  obtain ⟨_,ok⟩ := BrowserSubmission.submitted d
  obtain ⟨_,_,_,_,_,cap,_,_,_,safe⟩ := ok.budget
  exact ⟨cap,safe⟩

theorem recovered (ok : quote d = some f) :
    PayloadFee.recover f = (d.prep.stable.gas,rows d.prep.stable.fee) ∧ f.length ≤ 266 :=
  PayloadFee.recovered (budget d).2 (budget d).1 ok

/-- Changing the gas limit or any ordered charge term changes the fee
bytes whenever both deliveries successfully encode their quotes. -/
theorem same (a : quote d = some f) (b : quote e = some g) :
    f = g ↔ d.prep.stable.gas = e.prep.stable.gas ∧
      rows d.prep.stable.fee = rows e.prep.stable.fee := by
  constructor
  · rintro rfl
    exact Prod.mk.inj ((recovered a).1.symm.trans (recovered b).1)
  · rintro ⟨gas,limits⟩
    apply Option.some.inj
    rw [← a,← b,quote,quote,(budget d).2.2.1,(budget e).2.2.1,gas,limits]

end SoraSwap.QuoteTerms

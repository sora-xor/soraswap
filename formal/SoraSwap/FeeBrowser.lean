/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadReceipt
import SoraSwap.FeeDecimal
import SoraSwap.ManifestFees

/-! Read the limits from the signed browser transaction. IDs are the
raw asset UUIDs. Normalized amounts are in 10⁻²⁸ principal units. -/
namespace SoraSwap.FeeBrowser

open ManifestFees (Charge Intent Canonical)
open PayloadCharge (Terms terms)
open NoritoChecksum (Bytes)
open CallBudget (Fee SafeQuote)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open PayloadReceipt (Signed)

def decimal (x : Terms) : FeeDecimal.Decimal := ⟨x.mantissa,x.scale⟩

def charge (x : Terms) : Charge :=
  ⟨if x.component = 0 then .nexus else .pipelineGas,
    (AssetAddress.parse x.asset).getD [],FeeDecimal.units (decimal x)⟩

def decoded (raw : Bytes) : Intent :=
  let f := PayloadFee.recover (CallPayload.restore raw).fee
  ⟨none,some f.1,f.2.map charge⟩

def limits (f : Fee) := (PayloadFee.rows f).map charge

def Authentic (f : Fee) :=
  ∀ x ∈ PayloadFee.rows f, FeeDecimal.Valid (decimal x) ∧ x.component ≤ 1 ∧
    AssetAddress.uuid (charge x).asset ∧ AssetAddress.render (charge x).asset = x.asset

variable {f : Fee} {limit : Nat} {raw : Bytes}

theorem built {xs : List Terms} {ys : List Bytes} (h : xs.mapM PayloadCharge.build = some ys) :
    ∀ x ∈ xs, ∃ bs, PayloadCharge.build x = some bs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨bs,ok,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,got,_⟩ := Option.bind_eq_some_iff.mp r
    exact List.forall_mem_cons.mpr ⟨⟨bs,ok⟩,ih got⟩

theorem authentic (safe : SafeQuote limit f) (ok : PayloadFee.build f.gas (PayloadFee.rows f) = some raw) :
    Authentic f := by
  obtain ⟨_,got,_⟩ := Option.map_eq_some_iff.mp ok
  intro x mem
  obtain ⟨_,yes⟩ := built got x mem
  obtain ⟨canon,id,parse,_⟩ := PayloadCharge.canonical yes
  have valid := AssetAddress.exact.mp parse
  obtain ⟨c,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨k,s,_,m⟩ := PayloadCharge.good safe c member
  exact ⟨⟨s,m,canon⟩,k,by simpa [charge,parse] using valid⟩

theorem shape (safe : SafeQuote limit f) : Canonical (limits f) := by
  constructor
  · intro y mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp h
    have pos := (PayloadCharge.good safe c member).2.2.1
    exact Nat.mul_pos pos (FeeDecimal.positive _)
  · obtain ⟨_,_,len,_,order,_⟩ := safe
    unfold limits PayloadFee.rows
    generalize f.charges = xs at *
    match xs with
    | [] => simp
    | [x] => simp
    | [x,y] =>
      obtain ⟨a,b⟩ := order x y rfl
      simp [charge,terms,a,b,CallBudget.order]
    | x :: y :: z :: tail => simp at len

variable {c : Context} {p : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
    {t : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String} {image fee : Bytes}
    {args : Option Bytes}

theorem recover (ok : Signed p chain d t vs sig image args fee) :
    decoded d.exchange.draft.payload = ⟨none,some d.prep.stable.gas,limits d.prep.stable.fee⟩ ∧
    decoded d.exchange.localPayload = decoded d.exchange.draft.payload ∧
    Authentic d.prep.stable.fee ∧ Canonical (decoded d.exchange.draft.payload).limits := by
  have eq : decoded d.exchange.draft.payload =
      ⟨none,some d.prep.stable.gas,limits d.prep.stable.fee⟩ := by
    rw [decoded,← ok.linked.submitted,CallPayload.recovered ok.linked.fits]
    change (let f := PayloadFee.recover fee; Intent.mk none (some f.1) (f.2.map charge)) = _
    rw [ok.limits]
    rfl
  exact ⟨eq,by rw [← ok.linked.localBytes,← ok.linked.submitted],
    authentic ok.quote ok.linked.payment,by rw [eq]; exact shape ok.quote⟩

end SoraSwap.FeeBrowser

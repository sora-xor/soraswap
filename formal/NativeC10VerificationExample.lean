/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Verification
import NativeC10ProtectionExample

/-!
Check observations against the independently settled synthetic SALE view.
Selected bytes and spending allowances can agree even when the complete
retained effects, packet boundaries, quotes or transaction differ.
-/
namespace SoraSwap.NativeC10VerificationExample

open NativeC10Host.Example (layout)
open NativeC10Example (batch create mint move burn)
open NativeC10Privacy (View select)
open NativeC10PrivacyExample (host view receipt attached wire good reads permit)
open NativeC10ProtectionExample (journal allow roundTrip modified)
open NativeProgramExample (opening creation)
open NativeHandlerIssuance (mintEvent burnEvent)
open NativeFunding (transfer)
open SignedFunding (unit)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def audit (predicted : Option (View 2)) (observed : View 2) :=
  NativeC10Verification.compare layout (fun _ => true) (fun _ => 0)
    opening.numeric.ledger journal predicted observed

def submitted : View 2 := ⟨host batch,some receipt⟩

theorem accepted :
    audit (some view) submitted = true ∧
    permit "SALE031" submitted good reads = true ∧
    select wire submitted good = some (CodeC10Slices.captured reads) ∧
    audit none submitted = false ∧
    NativeC10Verification.compare layout (fun _ => true) (fun _ => 0)
      opening.numeric.ledger [] (some view) submitted = false := by
  rw [attached]
  decide +kernel

def quoteChanged : View 2 := ⟨{host batch with gas := [3,3,3,4]},some receipt⟩
def grantChanged : View 2 :=
  let other := {move with origin := {move.origin with grant := none}}
  ⟨{host batch with rows := [create,mint,other,burn]},some receipt⟩
def contextChanged : View 2 :=
  let other := {move with origin := {move.origin with active := some ⟨0,41⟩}}
  ⟨{host batch with rows := [create,mint,other,burn]},some receipt⟩

-- An additional empty field changes packet structure but contributes no
-- bytes to the publication, frame or combined stream.
def pad (p : CodeC10Privacy.Packet) : CodeC10Privacy.Packet :=
  (p.1,p.2.map fun fields => ("" :: fields.1,fields.2))

def packetsChanged : View 2 :=
  let h := host batch
  ⟨{h with packets := h.packets.map pad},some receipt⟩

theorem sameStreams (ch : CodeC10Privacy.Channel) :
    CodeC10Privacy.stream ch packetsChanged.host.packets =
      CodeC10Privacy.stream ch submitted.host.packets := by
  cases ch <;> decide +kernel

/-- All four altered hosts still satisfy the owner and spending checks
and supply the exact selected bytes. The complete view detects each edit. -/
theorem hostEdits :
    ∀ tr ∈ [quoteChanged,grantChanged,contextChanged,packetsChanged],
      allow (fun _ => true) 0 tr = true ∧
      select wire tr good = some (CodeC10Slices.captured reads) ∧
      audit (some view) tr = false := by
  rw [attached]
  intro tr mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide +kernel

def orderChanged : View 2 :=
  ⟨host batch,some ⟨none,[creation,mintEvent,burnEvent,transfer]⟩⟩
def noReceipt : View 2 := ⟨host batch,none⟩
def denied : View 2 := ⟨host batch,some ⟨some .policy,[]⟩⟩

theorem receiptEdits :
    select wire orderChanged good = some (CodeC10Slices.captured reads) ∧
    audit (some view) orderChanged = false ∧
    audit (some view) noReceipt = false ∧ audit (some noReceipt) noReceipt = false ∧
    audit (some view) denied = false ∧ audit (some denied) denied = false := by
  rw [attached]
  decide +kernel

/-- The extra round trip fits the unprotected allowance, and the chosen
slices omit it. No choice of allowance can reconcile it with the original
predicted transaction. -/
theorem roundTripRefused :
    modified.outcome = some ⟨none,roundTrip⟩ ∧
    allow (fun _ => false) unit modified = true ∧
    select wire modified good = some (CodeC10Slices.captured reads) ∧
    NativeC10Verification.compare layout (fun _ => false) (fun _ => unit)
      opening.numeric.ledger journal (some view) modified = false ∧
    ∀ protect limit, NativeC10Verification.compare layout protect limit
      opening.numeric.ledger journal (some view) modified = false := by
  rw [attached]
  refine ⟨rfl,NativeC10ProtectionExample.refunded.2.2.1,by decide +kernel,by decide +kernel,?_⟩
  intro protect limit
  have different : decide (some submitted = some modified) = false := by decide +kernel
  change (decide (some submitted = some modified) && _) = false
  rw [different,Bool.false_and]

open NativeC10Example (fees start domains fresh)
open NativeC10PrivacyExample (names)
open NativeC10Verification (Public predict verify)

def sale : Public 2 :=
  ⟨journal,["soraswap.universal"],batch.map CodeC10HostQueue.Effect.origin⟩

def constants : CodeC10Exposure.Literals := ⟨"","SALE","29","1"⟩

theorem reconstructed :
    sale.complete = true ∧
    predict layout domains opening (some fresh) fees start names constants sale = some view := by
  exact ⟨by decide +kernel,rfl⟩

def validate (p : Public 2) :=
  verify layout (fun _ => true) (fun _ => 0) domains opening (some fresh) fees start names constants p

theorem validated :
    validate sale submitted = true ∧ validate sale modified = false ∧
    validate sale quoteChanged = false ∧ validate sale grantChanged = false ∧
    validate sale packetsChanged = false ∧ validate sale orderChanged = false := by
  unfold validate verify
  rw [reconstructed.2,attached]
  decide +kernel

theorem incomplete :
    {sale with homes := []}.complete = false ∧
    {sale with homes := sale.homes ++ ["spare"]}.complete = false ∧
    {sale with tags := sale.tags.drop 1}.complete = false ∧
    {sale with tags := sale.tags ++ sale.tags}.complete = false ∧
    {sale with journal := journal.drop 1}.complete = false := by
  decide +kernel

end SoraSwap.NativeC10VerificationExample

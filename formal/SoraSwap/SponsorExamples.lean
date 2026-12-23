/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorAudit
import SoraSwap.SponsorCases
import SoraSwap.RejectionCases

/-! Kernel checks on a two-account fixture. One unit here means a
whole token. Use the same direct gas and priced bytes for both paths.
The observation is synthetic and does not certify a signature. -/
namespace SoraSwap.SponsorExamples

open SponsorCases (cell book policy host user terms)
open FeeCases (layout before real rates unit finalBill request index)
open SponsorRejection (Context Report finish)
open SponsorReceipt (Selection)
open RejectionCases (terminal unpaid)
open RejectionSource (Source)
open SigningFiles (Bytes)

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

def intent := {request with sponsor := some ([2],7)}
def selection : Selection := ⟨[2],7,user.ops⟩
def source : Source :=
  ⟨⟨[1],[2],[3],1,9,1,8⟩,[1],[1],[1],11,2,.charged,intent,rates,[1],[1],some 2⟩
def budget : SponsorCapacity.Budget := ⟨10,13*unit,14*unit,16*unit,15*unit,unit⟩
def initial : SponsorPayment.Store 2 := ⟨book (cell (14*unit) unit (3*unit) (2*unit)),before⟩
def configured : SponsorPayment.Host 2 := {host with terms := terms budget}
def prep : RejectionWrites.Preparation := ⟨false,false,2,292⟩
def controls : RejectionOverlay.Controls :=
  ⟨⟨source.owner,9,some [1],some [1],some [1],0,false,true⟩,prep,
    false,false,true,true,true,false,false,true⟩
def record : RejectionMeter.Record := ⟨[1],[7],1⟩
def attempt : RejectionDelivery.Observation 2 :=
  ⟨source,⟨.ordinary,true,false,0,2,1⟩,controls,layout,FeeCases.accept,before,
    ⟨some ⟨0,2⟩,some record,1,0,true⟩,terminal,
    [.reserve ⟨10,0,0⟩ record,.vm 2,.close],some 5,[7]⟩
def ctx : Context 2 := ⟨attempt,selection,initial.book,[0],terms budget,fun _ => policy⟩

def values (s : SponsorPayment.Store 2) :=
  [(s.book [2] [1]).vault,(s.book [2] [1]).spent (.user 1 [1]),
    s.ledger.balance (index [1]) 0,s.ledger.balance (index [1]) 1,s.ledger.supply (index [1])]

def charged := [5*unit,11*unit,5*unit,6*unit,11*unit]

theorem successful :
    SponsorAdmission.accepts policy configured.terms (SponsorReceipt.request source selection)
      initial.book FeeCases.quoted = true ∧
    SponsorAdmission.covered FeeCases.quoted finalBill = true ∧
    (SponsorSettlement.success configured source selection initial prep real false 0).map
      (fun y => (values y.store,y.bill)) = some (charged,finalBill) := by
  decide +kernel

def read (c : Context 2) :=
  (finish c).map fun v => (values v.store,v.bill,v.controller,v.output.receipt.map fun r =>
    (r.payer,r.revision,r.value,r.gas,SponsorReceipt.validate source 292 r))

theorem rejected :
    read ctx = some (charged,some finalBill,some record,
      some (.program [2],some 7,3*unit,3,true)) := by
  decide +kernel

def rejectedBurn : Context 2 :=
  {ctx with input := {attempt with auth := SponsorCases.denyBurn,terminal := unpaid}}

theorem atomic :
    read rejectedBurn = some (values initial,none,none,none) ∧
    (finish {ctx with input := {attempt with terminal := {terminal with pending := true}}}).isNone ∧
    (finish {ctx with choice := {selection with revision := 6}}).isNone ∧
    (finish {ctx with input := {attempt with controls := {controls with deferred := true}}}).isNone := by
  decide +kernel

theorem blocked :
    let deny := {SponsorCases.rules with deny := [.call [3] [4] []]}
    let refuse := {policy with revisions := fun p _ => some (p,true,deny)}
    SponsorPolicy.resolve refuse user = false ∧
    read {ctx with decisions := fun _ => refuse,input := {attempt with terminal := unpaid}} =
      some (values initial,none,none,none) := by
  decide +kernel

end SoraSwap.SponsorExamples

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xContinuity
import SoraSwap.N3xIntentExamples

/-! Synthetic principal histories. These exercise the product decision
    with actual typed tickets, including a failed and retried deposit.
    The signer observations and native handler chain are separate. -/
namespace SoraSwap.N3xContinuityExamples
set_option exponentiation.threshold 512
open N3xIntentExamples
open N3xExecution.Projection
open N3xContinuity
open AssetPermitExamples (network users resolve)
open PostedHistory (Policy Batch lookup scan batch posted)
open MultiSigner (Call Step)
open AssetPermit (Approval)
open SignerTimeline (Population)

def payout := claim (.param "recipient")
def policy : Policy 3 := ⟨network,users,resolve,[deposit 36,burn,payout]⟩
def hub : Hub 3 := ⟨"n3x.n3x_hub",cfg,fun _ => ctx,fun t =>
  match N3xIntent.route t.signature.root with
  | some .claim => burnedPlan.book
  | some .burn => mintedPlan.book
  | _ => emptyBook⟩

def call (a : Approval 3) (plan : Plan 3) (auth : Ledger.Admit 3)
    (valid : CanonicalRequest.Valid a.ticket.request) : Call 3 :=
  ⟨⟨⟨a.ticket.signature.root,true,.assetOps,.none⟩,auth,plan.ops⟩,
    some (a.ticket.key,⟨a.ticket.request,valid⟩)⟩

def fund (auth : Ledger.Admit 3) := call (deposit 36) mintedPlan auth
  ⟨rfl,by decide,by simp [deposit,AssetPermitExamples.approve,AssetPermitExamples.request]⟩

def redeem := call burn burnedPlan ctx.auth
  ⟨rfl,by decide,by simp [burn,AssetPermitExamples.approve,AssetPermitExamples.request]⟩

def pay := call payout paidPlan ctx.auth
  ⟨rfl,by decide,by simp [payout,claim,AssetPermitExamples.approve,AssetPermitExamples.request]⟩

def pass (src dst : Fin 3) : Call 3 :=
  ⟨⟨⟨"other.transfer",true,.assetOps,.write .transfer⟩,ctx.auth,
    [⟨13,.transfer src dst (units 1)⟩]⟩,none⟩

def history (p : Population) : List (Step p 3) :=
  [.invoke (fund denyMint.auth),.invoke (fund ctx.auth),.invoke (pass 0 2),.invoke (pass 2 0),
   .invoke redeem,.invoke pay]

def start : Cursor := ⟨emptyBook,0⟩
def minted : Cursor := ⟨mintedPlan.book,0⟩
def burned : Cursor := ⟨burnedPlan.book,0⟩
def paid : Cursor := ⟨paidPlan.book,units 5⟩

private theorem different {a b : Approval 3}
    (first : AssetIntent.Valid network users AssetSignatures.all a.ticket)
    (other : AssetIntent.Valid network users AssetSignatures.all b.ticket)
    (ne : a.ticket.method ≠ b.ticket.method) :
    AssetPermit.matchesRequest 0 a.ticket.request b = false := by
  apply Bool.eq_false_iff.mpr
  intro eq
  have req := (of_decide_eq_true eq).2
  have same : b.ticket.fields = a.ticket.fields := by rw [AssetIntent.Ticket.fields,req]; rfl
  exact ne (Option.some.inj (first.entry.symm.trans (same ▸ other.entry)))

theorem selected :
    lookup policy (batch (fund ctx.auth)) = some (deposit 36) ∧
    lookup policy (batch redeem) = some burn ∧ lookup policy (batch pay) = some payout := by
  have x := funded.issued.valid
  have y := redeemed.issued.valid
  have z : AssetIntent.Valid network users AssetSignatures.all payout.ticket := fees.issued.valid
  have aa : AssetPermit.matchesRequest 0 (deposit 36).ticket.request (deposit 36) = true := by
    simp [AssetPermit.matchesRequest]; rfl
  have bb : AssetPermit.matchesRequest 0 burn.ticket.request burn = true := by
    simp [AssetPermit.matchesRequest]; rfl
  have cc : AssetPermit.matchesRequest 0 payout.ticket.request payout = true := by
    simp [AssetPermit.matchesRequest]; rfl
  refine ⟨PostedHistory.lookup_iff.mpr ⟨0,_,rfl,rfl,?_,funded.issued.valid,funded.issued.issued⟩,
    PostedHistory.lookup_iff.mpr ⟨0,_,rfl,rfl,?_,redeemed.issued.valid,redeemed.issued.issued⟩,
    PostedHistory.lookup_iff.mpr ⟨0,_,rfl,rfl,?_,fees.issued.valid,fees.issued.issued⟩⟩ <;>
    simp only [policy,List.filter_cons,aa,bb,cc,different x y (by decide),different y x (by decide),
      different x z (by decide),different z x (by decide),different y z (by decide),
      different z y (by decide),List.filter_nil,Bool.false_eq_true,ite_true,ite_false]

theorem steps :
    step policy hub start (batch (fund ctx.auth)) = some minted ∧
    step policy hub minted (batch redeem) = some burned ∧
    step policy hub burned (batch pay) = some paid := by
  simp only [step,selected.1,selected.2.1,selected.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem projected (p : Population) :
    posted opening (history p) = [batch (fund ctx.auth),batch (pass 0 2),batch (pass 2 0),
      batch redeem,batch pay] := by rfl

theorem replay (p : Population) :
    Checked policy hub start opening (history p) paid ∧
    ((posted opening (history p)).map (fee hub)).sum = units 5 ∧
    (MultiSigner.ledger opening (history p)).supply 13 = 0 ∧
    (MultiSigner.ledger opening (history p)).balance 12 2 = units 3 := by
  have ok : scan (step policy hub) start (posted opening (history p)) = some paid := by
    have sent : step policy hub minted (batch (pass 0 2)) = some minted := rfl
    have back : step policy hub minted (batch (pass 2 0)) = some minted := rfl
    simp only [projected,scan,steps.1,steps.2.1,steps.2.2,sent,back,Option.bind_some]
  have init : Valid hub start opening := N3xExecution.start (c := cfg) (l := opening) rfl (fun _ => rfl)
  exact ⟨verified init ok,by rw [projected]; rfl,rfl,rfl⟩

/-- The burn quote does not read accrued fee counters. Altering one of
    those counters leaves the quote and permit intact, but fails replay. -/
def stale : Hub 3 :=
  { hub with expected := fun t =>
    if t.method = "burn_and_redeem" then {mintedPlan.book with mintFees := 0}
    else hub.expected t }

theorem refuses_stale :
    N3xIntent.review network users AssetSignatures.all resolve stale.quote burn = true ∧
    step policy stale start (batch (fund ctx.auth)) = some minted ∧
    step policy stale minted (batch redeem) = none ∧
    ∀ p, scan (step policy stale) start (posted opening (history p)) = none := by
  have compile := AssetPermit.compile_iff.mpr ⟨redeemed.issued.valid,redeemed.issued.issued⟩
  have fundOk : step policy stale start (batch (fund ctx.auth)) = some minted := by
    simp only [step,selected.1]
    rfl
  have bad : step policy stale minted (batch redeem) = none := by
    simp only [step,selected.2.1]
    rfl
  refine ⟨?_,fundOk,bad,?_⟩
  · simp only [N3xIntent.review,compile]
    rfl
  · intro p
    have sent : step policy stale minted (batch (pass 0 2)) = some minted := rfl
    have back : step policy stale minted (batch (pass 2 0)) = some minted := rfl
    simp only [projected,scan,fundOk,sent,back,bad,Option.bind_some,Option.bind_none]

theorem boundaries :
    step policy hub paid (batch pay) = none ∧
    step policy hub minted ⟨"other.transfer",none,[⟨10,.transfer 1 2 (units 1)⟩]⟩ = none ∧
    step policy hub minted ⟨"other.issue",none,[⟨13,.mint 2 (units 1)⟩]⟩ = none ∧
    step policy hub minted ⟨"n3x.n3x_hub.set_target_tolerance_bps",none,[]⟩ = none ∧
    step policy {hub with address := "different"} start (batch (fund ctx.auth)) = none := by
  simp only [step,selected.1,selected.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.N3xContinuityExamples

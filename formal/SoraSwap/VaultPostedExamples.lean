/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.VaultPosted
import SoraSwap.AssetPermitExamples

/-!
A synthetic deposit of two units, followed by burning one share and
claiming one unit at maturity. A second payment would still fit the
custody balance. The request's paid status prevents it. The request tags
are supplied here independently of browser authentication.
-/
namespace SoraSwap.VaultPostedExamples
open AssetPermitExamples (approve network users resolve run instantiate singleton)
open AssetPermit (Approval matchesRequest)
open VaultPosted (Manager Route step)
open PostedHistory (Policy batch posted scan lookup lookup_iff)
open MultiSigner (Call Step)
open SignerTimeline (Population)

set_option exponentiation.threshold 512

def unit := 10 ^ 28
def cfg : Vault.Config 3 := ⟨10,30,by decide,1,2,true,0⟩
def manager (height : Nat) : Manager 3 1 :=
  ⟨"vaults.manager","pool",cfg,fun _ => "r",fun _ _ _ => Subsingleton.elim _ _,
   fun _ => false,fun t => if t.method = "claim_redeem" then height
    else if t.method = "request_redeem" then 6 else 5⟩

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else if a = 30 then .unlimited else .absent,
   fun a => if a = 10 then 2 * unit else 0,
   fun a i => if a = 10 ∧ i = 0 then 2 * unit else 0⟩

def deposit :=
  approve "vaults.manager" "deposit" Route.deposit.signature.params
    [("vault_id","pool"),("amount","2")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount"),
     .mint (.fixed 30) .authority (.param "amount")]

def redeem :=
  approve "vaults.manager" "request_redeem" Route.request.signature.params
    [("vault_id","pool"),("request_id","r"),("shares","1")]
    [.burn (.fixed 30) .authority (.param "shares")]

def claim :=
  approve "vaults.manager" "claim_redeem" Route.claim.signature.params
    [("request_id","r")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted unit)]

def policy : Policy 3 := ⟨network,users,resolve,[deposit,redeem,claim]⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def call (a : Approval 3) (plan : AssetAccess.Plan) (ops : List (Ledger.Op 3))
    (valid : CanonicalRequest.Valid a.ticket.request) : Call 3 :=
  ⟨⟨⟨a.ticket.signature.root,true,.assetOps,plan⟩,allow,ops⟩,
    some (a.ticket.key,⟨a.ticket.request,valid⟩)⟩

def fund := call deposit (.both (.write .transfer) (.write .mint))
  [⟨10,.transfer 0 1 (2 * unit)⟩,⟨30,.mint 0 (2 * unit)⟩]
  ⟨rfl,by decide,by simp [deposit,approve,AssetPermitExamples.request]⟩
def burn := call redeem (.write .burn) [⟨30,.burn 0 unit⟩]
  ⟨rfl,by decide,by simp [redeem,approve,AssetPermitExamples.request]⟩
def pay := call claim (.write .transfer) [⟨10,.transfer 1 0 unit⟩]
  ⟨rfl,by decide,by simp [claim,approve,AssetPermitExamples.request]⟩

private theorem different {a b : Approval 3}
    (first : AssetIntent.Valid network users AssetSignatures.all a.ticket)
    (other : AssetIntent.Valid network users AssetSignatures.all b.ticket)
    (ne : a.ticket.method ≠ b.ticket.method) :
    matchesRequest 0 a.ticket.request b = false := by
  apply Bool.eq_false_iff.mpr
  intro eq
  have req := (of_decide_eq_true eq).2
  have same : b.ticket.fields = a.ticket.fields := by rw [AssetIntent.Ticket.fields,req]; rfl
  exact ne (Option.some.inj (first.entry.symm.trans (same ▸ other.entry)))

theorem selected :
    lookup policy (batch fund) = some deposit ∧
    lookup policy (batch burn) = some redeem ∧ lookup policy (batch pay) = some claim := by
  have minted : run deposit = some fund.inv.ops := by
    unfold deposit
    rw [instantiate] <;> decide +kernel
  have burned : run redeem = some burn.inv.ops := by
    unfold redeem
    rw [instantiate] <;> decide +kernel
  have sent : run claim = some pay.inv.ops := by
    unfold claim
    rw [instantiate] <;> decide +kernel
  rw [singleton] at minted burned sent
  obtain ⟨x,xs⟩ := AssetPermit.compile_iff.mp minted
  obtain ⟨y,ys⟩ := AssetPermit.compile_iff.mp burned
  obtain ⟨z,zs⟩ := AssetPermit.compile_iff.mp sent
  have aa : matchesRequest 0 deposit.ticket.request deposit = true := decide_eq_true ⟨rfl,rfl⟩
  have bb : matchesRequest 0 redeem.ticket.request redeem = true := decide_eq_true ⟨rfl,rfl⟩
  have cc : matchesRequest 0 claim.ticket.request claim = true := decide_eq_true ⟨rfl,rfl⟩
  refine ⟨lookup_iff.mpr ⟨0,deposit.ticket.request,rfl,rfl,?_,x,xs⟩,
    lookup_iff.mpr ⟨0,redeem.ticket.request,rfl,rfl,?_,y,ys⟩,
    lookup_iff.mpr ⟨0,claim.ticket.request,rfl,rfl,?_,z,zs⟩⟩ <;>
    simp only [policy,List.filter_cons,aa,bb,cc,different x y (by decide),different y x (by decide),
      different x z (by decide),different z x (by decide),different y z (by decide),
      different z y (by decide),List.filter_nil,Bool.false_eq_true,ite_true,ite_false]

def start : Vault.State 3 1 := Vault.initial cfg opening 0
def funded := VaultExecution.commit cfg allow {start with slot := 5} 0 (.deposit (2 * unit))
def pending := VaultExecution.commit cfg allow {funded with slot := 6} 0 (.request 0 unit)
def paid := VaultExecution.commit cfg allow {pending with slot := 7} 0 (.claim 0)

theorem initial : VaultRelease.Valid cfg start := by
  apply VaultRelease.Valid.initial _ rfl
  intro a
  by_cases hit : a = 10
  · subst a; decide +kernel
  · simp [opening,hit]; rfl

theorem steps :
    step policy (manager 7) start (batch fund) = some funded ∧
    step policy (manager 7) funded (batch burn) = some pending ∧
    step policy (manager 7) pending (batch pay) = some paid := by
  have method : VaultPosted.route (batch fund).name = some .deposit := rfl
  have amount : VaultPosted.read (manager 7) deposit.ticket .deposit =
      some (.deposit (2 * unit)) := rfl
  simp only [step,selected.1,selected.2.1,selected.2.2,Option.bind_eq_bind,Option.bind_some,
    method,amount]
  exact ⟨rfl,rfl,rfl⟩

theorem balances :
    funded.shares = 2 * unit ∧ funded.ledger.balance 10 1 = 2 * unit ∧
    pending.ledger.supply 30 = unit ∧ pending.pending = unit ∧
    pending.request 0 = some ⟨0,unit,7⟩ ∧
    paid.status 0 = .paid ∧ paid.pending = 0 ∧ paid.assets = unit ∧
    paid.ledger.balance 10 0 = unit ∧ paid.ledger.balance 10 1 = unit ∧
    paid.ledger.supply 10 = 2 * unit ∧ paid.ledger.balance 30 0 = unit := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied : Call 3 :=
  {fund with inv := {fund.inv with auth := fun _ op => decide (op.asset = 10)}}
def history (p : Population) : List (Step p 3) :=
  [.invoke denied,.invoke fund,.invoke burn,.invoke pay]

theorem rollback (p : Population) :
    (∃ u, Ledger.run denied.inv.auth opening (fund.inv.ops.take 1) = some u ∧
      Ledger.run denied.inv.auth u (fund.inv.ops.drop 1) = none) ∧
    Ledger.commit denied.inv.auth opening denied.inv.ops = opening ∧
    posted opening (history p) = [batch fund,batch burn,batch pay] := by
  exact ⟨⟨_,rfl,rfl⟩,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy (manager 7)) start (posted opening (history p)) = some paid ∧
    MultiSigner.ledger opening (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  simp only [(rollback p).2.2,scan,steps.1,steps.2.1,steps.2.2,Option.bind_some]

theorem checked (p : Population) :
    VaultPosted.Checked policy (manager 7) start (history p) paid :=
  VaultPosted.verified ⟨initial,fun _ _ => rfl⟩ (replay p).1

def occupied : Manager 3 1 := {manager 7 with other := fun s => decide (s = "r")}

theorem refused :
    step policy {manager 7 with vault := "other"} start (batch fund) = none ∧
    step policy occupied funded (batch burn) = none ∧
    step policy occupied pending (batch pay) = none ∧
    step policy (manager 7) pending (batch burn) = none ∧
    step policy (manager 6) pending (batch pay) = none ∧
    step policy (manager 7) paid (batch pay) = none := by
  simp only [step,selected.1,selected.2.1,selected.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Principal transfers alone would accept the repeated payout. -/
theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy (manager 7)) start
      (posted opening (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.2.2.2.2.2,Option.bind_none]

end SoraSwap.VaultPostedExamples

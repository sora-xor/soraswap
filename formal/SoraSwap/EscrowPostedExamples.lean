/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowPosted
import SoraSwap.AssetPermitExamples

/-!
Synthetic approval books and request tags. Both examples leave enough
surplus for the ledger to admit a duplicate. Only the product state
distinguishes that extra payment from an authorized first settlement.
Signer observations and native handler traces are separate evidence.
-/
namespace SoraSwap.EscrowPostedExamples
open AssetPermitExamples (approve network users resolve run instantiate singleton)
open AssetPermit (Approval matchesRequest)
open MultiSigner (Call Step)
open SignerTimeline (Population)
open EscrowPosted (Manager State Route step Ready)
open PostedHistory (Policy lookup lookup_iff scan posted batch)
open EscrowExecution.Projection (initial applyCall)

set_option exponentiation.threshold 512

def unit := 10 ^ 28
def cfg : Escrow.Config 3 := ⟨1,2,fun _ => unit,by intro; decide⟩
def allow : Ledger.Admit 3 := fun _ _ => true

def identify (raw : String) := if raw = "order" then some 1 else none

theorem inverse : ∀ raw id, identify raw = some id → (fun _ : Nat => "order") id = raw := by
  intro raw id found
  unfold identify at found
  split at found
  · exact Eq.symm (by assumption)
  · contradiction

def call (a : Approval 3) (plan : AssetAccess.Plan) (ops : List (Ledger.Op 3))
    (valid : CanonicalRequest.Valid a.ticket.request) : Call 3 :=
  ⟨⟨⟨a.ticket.signature.root,true,.assetOps,plan⟩,allow,ops⟩,
    some (a.ticket.key,⟨a.ticket.request,valid⟩)⟩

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

namespace Conditional

def manager : Manager 3 :=
  ⟨.escrow,"escrow.conditional_escrow",cfg,identify,fun _ => "order",inverse,
   fun t => if t.method = "open_escrow" then 2 else 3,fun _ => some ("order",7),fun _ => true⟩

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 2 * unit else 0,
   fun a i => if a = 10 ∧ i ≠ 2 then unit else 0⟩

def deposit :=
  approve "escrow.conditional_escrow" "open_escrow" Route.openEscrow.signature.params
    [("escrow_id","order"),("taker","treasury"),("asset","base"),("amount","1"),
     ("expiry_slot","3"),("condition_code","7")]
    [.transfer (.param "asset") .authority (.fixed 1) (.param "amount")]

def trigger :=
  approve "escrow.conditional_escrow" "native_by_call_settle" Route.trigger.signature.params []
    [.transfer (.fixed 10) (.fixed 1) (.fixed 2) (.quoted unit)]

def cancel :=
  approve "escrow.conditional_escrow" "cancel_escrow" Route.cancelEscrow.signature.params
    [("escrow_id","order")] [.transfer (.fixed 10) (.fixed 1) .authority (.quoted unit)]

def policy : Policy 3 := ⟨network,users,resolve,[deposit,trigger,cancel]⟩
def fund := call deposit (.write .transfer) [⟨10,.transfer 0 1 unit⟩]
  ⟨rfl,by decide,by simp [deposit,approve,AssetPermitExamples.request]⟩
def pay := call trigger (.write .transfer) [⟨10,.transfer 1 2 unit⟩]
  ⟨rfl,by decide,by simp [trigger,approve,AssetPermitExamples.request]⟩
def exit := call cancel (.write .transfer) [⟨10,.transfer 1 0 unit⟩]
  ⟨rfl,by decide,by simp [cancel,approve,AssetPermitExamples.request]⟩

theorem selected :
    lookup policy (batch fund) = some deposit ∧
    lookup policy (batch pay) = some trigger ∧ lookup policy (batch exit) = some cancel := by
  have funded : run deposit = some fund.inv.ops := by
    unfold deposit
    rw [instantiate] <;> decide +kernel
  have accepted : run trigger = some pay.inv.ops := by
    unfold trigger
    rw [instantiate] <;> decide +kernel
  have sent : run cancel = some exit.inv.ops := by
    unfold cancel
    rw [instantiate] <;> decide +kernel
  rw [singleton] at funded accepted sent
  obtain ⟨x,xs⟩ := AssetPermit.compile_iff.mp funded
  obtain ⟨y,ys⟩ := AssetPermit.compile_iff.mp accepted
  obtain ⟨z,zs⟩ := AssetPermit.compile_iff.mp sent
  have aa : matchesRequest 0 deposit.ticket.request deposit = true := decide_eq_true ⟨rfl,rfl⟩
  have bb : matchesRequest 0 trigger.ticket.request trigger = true := decide_eq_true ⟨rfl,rfl⟩
  have cc : matchesRequest 0 cancel.ticket.request cancel = true := decide_eq_true ⟨rfl,rfl⟩
  refine ⟨lookup_iff.mpr ⟨0,deposit.ticket.request,rfl,rfl,?_,x,xs⟩,
    lookup_iff.mpr ⟨0,trigger.ticket.request,rfl,rfl,?_,y,ys⟩,
    lookup_iff.mpr ⟨0,cancel.ticket.request,rfl,rfl,?_,z,zs⟩⟩ <;>
    simp only [policy,List.filter_cons,aa,bb,cc,different x y (by decide),different y x (by decide),
      different x z (by decide),different z x (by decide),different y z (by decide),
      different z y (by decide),List.filter_nil,Bool.false_eq_true,ite_true,ite_false]

def start : State 3 := ⟨initial opening,1⟩
def funded : State 3 := ⟨applyCall .escrow cfg ⟨0,2,true,none,none,allow⟩ start.book 1
  (.openEscrow 2 10 unit 3 7),2⟩
def paid : State 3 := ⟨applyCall .escrow cfg ⟨0,3,true,some 1,some 7,allow⟩ funded.book 1 .trigger,3⟩

theorem ready : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    · simp [opening,hit]; rfl
  obtain ⟨safe,_,rest⟩ := EscrowExecution.accounting (v := .escrow) (c := cfg) backed .start
  exact ⟨safe,rest⟩

theorem steps :
    step policy manager start (batch fund) = some funded ∧
    step policy manager funded (batch pay) = some paid ∧
    (step policy manager funded (batch exit)).isSome = true := by
  simp only [step,selected.1,selected.2.1,selected.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem balances :
    funded.ledger.balance 10 1 = 2 * unit ∧
    paid.ledger.balance 10 1 = unit ∧ paid.ledger.balance 10 2 = unit ∧
    paid.ledger.supply 10 = 2 * unit ∧
    (paid.book.book 1).bind Escrow.Row.result = some ⟨0,3,.accepted 7 true⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 3) := [.invoke fund,.invoke pay]

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  have list : posted start.ledger (history p) = [batch fund,batch pay] := rfl
  refine ⟨?_,rfl⟩
  simp only [list,scan,steps.1,steps.2.1,Option.bind_some]

theorem checked (p : Population) : EscrowPosted.Checked policy manager start (history p) paid :=
  EscrowPosted.verified ready (replay p).1

theorem refused :
    step policy {manager with event := fun _ => none} funded (batch pay) = none ∧
    step policy {manager with event := fun _ => some ("other",7)} funded (batch pay) = none ∧
    step policy {manager with event := fun _ => some ("order",8)} funded (batch pay) = none ∧
    step policy {manager with now := fun _ => 4} funded (batch pay) = none ∧
    step policy {manager with now := fun _ => 1} funded (batch pay) = none ∧
    step policy {manager with assetOps := fun _ => false} funded (batch pay) = none ∧
    step policy manager paid (batch pay) = none ∧
    step policy manager paid (batch exit) = none := by
  simp only [step,selected.2.1,selected.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A competing cancellation uses a separate approved request. -/
theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger exit.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke exit])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke exit] : List (Step p 3)) = [batch exit] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.2.2.2.2.2.2.2,Option.bind_none]

end Conditional

namespace Intent

def manager : Manager 3 :=
  ⟨.router,"intents.settlement_router",cfg,identify,fun _ => "order",inverse,
   fun _ => 10,fun _ => none,fun _ => true⟩

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 20 then .closed else .absent,
   fun a => if a = 10 then 22 * unit else if a = 20 then 8 * unit else 0,
   fun a i => if a = 10 ∧ i ≠ 0 then 11 * unit else if a = 20 ∧ i = 0 then 8 * unit else 0⟩

def maker : EscrowExecution.Context 3 := ⟨2,9,true,none,none,allow⟩
def offer : EscrowExecution.Call 3 := .openIntent 10 20 (11 * unit) (4 * unit) 1500 10 5

/-- The initial custody surplus can mask an extra payout. The maker
    posts eleven additional input units before the solver's interval. -/
def start : State 3 := ⟨applyCall .router cfg maker (initial opening) 1 offer,9⟩

theorem ready : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    by_cases other : a = 20
    · subst a; decide +kernel
    · simp [opening,hit,other]; rfl
  have hist : EscrowExecution.History .router cfg (initial opening) start.book :=
    .next .start maker 1 offer
  obtain ⟨safe,_,rest⟩ := EscrowExecution.accounting backed hist
  exact ⟨safe,rest⟩

def fill :=
  approve "intents.settlement_router" "fill_intent" Route.fill.signature.params
    [("intent_id","order"),("amount_out","4")]
    [.transfer (.fixed 20) .authority (.fixed 2) (.param "amount_out"),
     .transfer (.fixed 10) (.fixed 1) .authority (.quoted (10 * unit)),
     .transfer (.fixed 10) (.fixed 1) (.fixed 2) (.quoted unit)]

def policy : Policy 3 := ⟨network,users,resolve,[fill]⟩
def pay := call fill (.both (.write .transfer) (.both (.write .transfer) (.write .transfer)))
  [⟨20,.transfer 0 2 (4 * unit)⟩,⟨10,.transfer 1 0 (10 * unit)⟩,⟨10,.transfer 1 2 unit⟩]
  ⟨rfl,by decide,by simp [fill,approve,AssetPermitExamples.request]⟩

theorem selected : lookup policy (batch pay) = some fill := by
  have ok : run fill = some pay.inv.ops := by
    unfold fill
    rw [instantiate] <;> decide +kernel
  rw [singleton] at ok
  obtain ⟨valid,issued⟩ := AssetPermit.compile_iff.mp ok
  have hit : matchesRequest 0 fill.ticket.request fill = true := decide_eq_true ⟨rfl,rfl⟩
  refine lookup_iff.mpr ⟨0,fill.ticket.request,rfl,rfl,?_,valid,issued⟩
  simp only [policy,List.filter_cons,hit,ite_true,List.filter_nil]

def paid : State 3 := ⟨applyCall .router cfg ⟨0,10,true,none,none,allow⟩ start.book 1 (.fill (4 * unit)),10⟩

theorem accepted : step policy manager start (batch pay) = some paid := by
  simp only [step,selected,Option.bind_eq_bind,Option.bind_some]
  rfl

/-- A 15% fee on eleven units rounds down to one whole unit. -/
theorem balances :
    start.ledger.balance 10 1 = 22 * unit ∧
    paid.ledger.balance 10 0 = 10 * unit ∧ paid.ledger.balance 10 1 = 11 * unit ∧
    paid.ledger.balance 10 2 = unit ∧ paid.ledger.balance 20 0 = 4 * unit ∧
    paid.ledger.balance 20 2 = 4 * unit ∧ paid.ledger.supply 10 = 22 * unit ∧
    paid.ledger.supply 20 = 8 * unit ∧
    (paid.book.book 1).bind Escrow.Row.result = some ⟨0,10,.filled (4 * unit) unit⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied : Call 3 :=
  {pay with inv := {pay.inv with auth := fun _ op => decide (op ≠ ⟨10,.transfer 1 2 unit⟩)}}

def history (p : Population) : List (Step p 3) := [.invoke denied,.invoke pay]

theorem rollback (p : Population) :
    (∃ u, Ledger.run denied.inv.auth start.ledger (pay.inv.ops.take 2) = some u ∧
      Ledger.run denied.inv.auth u (pay.inv.ops.drop 2) = none) ∧
    Ledger.commit denied.inv.auth start.ledger denied.inv.ops = start.ledger ∧
    posted start.ledger (history p) = [batch pay] :=
  ⟨⟨_,rfl,rfl⟩,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  simp only [(rollback p).2.2,scan,accepted,Option.bind_some]

theorem checked (p : Population) : EscrowPosted.Checked policy manager start (history p) paid :=
  EscrowPosted.verified ready (replay p).1

theorem refused :
    step policy {manager with venue := .escrow} start (batch pay) = none ∧
    step policy {manager with address := "other"} start (batch pay) = none ∧
    step policy {manager with now := fun _ => 11} start (batch pay) = none ∧
    step policy manager paid (batch pay) = none := by
  simp only [step,selected]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.2.2.2,Option.bind_none]

end Intent

end SoraSwap.EscrowPostedExamples

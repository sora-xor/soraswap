/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgePosted
import SoraSwap.PostedExamples

/-!
Synthetic local operations. Two routes share one key. A second key uses
the same balance. An inbound release cannot use the second key's locks.
The proof authority and message names are fixtures, with no remote proof.
-/
namespace SoraSwap.BridgePostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open BridgePosted (Manager State Route Ready step keys)
open BridgeCustody (allocated)
open Settlement (Call settle)
open MultiSigner (Step)
open PostedHistory (batch posted scan lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512

def unit := 10 ^ 28

def name : Nat → String
  | 0 => "first"
  | 1 => "second"
  | 2 => "target"
  | 3 => "outbound"
  | 4 => "message"
  | _ => "asset"

def manager : Manager 3 where
  address := "bridge.sccp_bridge"
  listing := false
  enabled := true
  treasury := 2
  coin := 10
  fee := unit
  registry := ⟨fun path => if path = 2 then 1 else 0,fun _ => 10,fun _ => 1,fun _ => 0⟩
  controls := ⟨fun path => decide (path ≤ 2),fun _ => true,fun _ => false,0⟩
  locals := [0,1]
  identify := fun raw => (List.range 6).find? fun k => decide (name k = raw)
  name := name
  inverse := by
    intro raw id found
    have hit := List.find?_some found
    exact of_decide_eq_true hit
  assetOps := fun _ => true

def listing := {manager with listing := true}

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 5 * unit else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 3 * unit else if i = 1 then 2 * unit else 0⟩

def start : State 3 :=
  ⟨{Settlement.initial opening with locked := fun key => if key = 1 then unit else 0},
    fun key => if key ≤ 1 then some ⟨10,2,0,0,unit⟩ else none⟩

theorem ready : Ready manager start := by
  refine ⟨?_,by decide +kernel,?_,?_⟩
  · intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    · simp [State.ledger,start,Settlement.initial,opening,hit]; rfl
  · intro k pos
    by_cases same : k = 1
    · subst k; decide +kernel
    · simp [start,same] at pos
  · intro asset vault
    by_cases same : asset = 10
    · subst asset
      have finite : vault = 0 ∨ vault = 1 ∨ vault = 2 := by omega
      rcases finite with rfl | rfl | rfl <;> decide +kernel
    · simp [keys,manager,allocated,Ne.symm same]

def send : Item :=
  ⟨approve "bridge.sccp_bridge" "lock_to_remote" Route.lock.signature.params
    [("route","first"),("transfer","outbound"),("recipient","target"),("amount","2")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def release : Item :=
  ⟨approve "bridge.sccp_bridge" "finalize_inbound" Route.finalize.signature.params
    [("route","second"),("message_id","message"),("recipient","treasury"),("amount","1")]
    [.transfer (.fixed 10) (.fixed 1) (.param "recipient") (.param "amount")],
   [⟨10,.transfer 1 2 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def enroll : Item :=
  ⟨approve "bridge.sccp_bridge" "register_bridge_asset" Route.register.signature.params
    [("asset_key","asset"),("asset","sale"),("home_domain","2"),("decimals","5")]
    [.transfer (.fixed 10) .authority (.fixed 2) (.quoted unit)],
   [⟨10,.transfer 0 2 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [send,release,enroll]
def policy := PostedExamples.policy items
def lock := call send
def pay := call release
def listAsset := call enroll

theorem picked :
    lookup policy (batch lock) = some send.approval ∧
    lookup policy (batch pay) = some release.approval ∧
    lookup policy (batch listAsset) = some enroll.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _)))⟩

def outbound : Call 3 := ⟨0,3,2 * unit,.send 0 2⟩
def inbound : Call 3 := ⟨1,4,unit,.receive 0 2⟩

def locked : State 3 :=
  ⟨Settlement.record manager.registry start.cash outbound (Ledger.commit allow opening lock.inv.ops),
   start.entries⟩
def paid : State 3 :=
  ⟨Settlement.record manager.registry locked.cash inbound (Ledger.commit allow locked.ledger pay.inv.ops),
   start.entries⟩
def listed := BridgePosted.write listing start 0 (Ledger.commit allow opening listAsset.inv.ops)
  (.register 5 20 2 5)

theorem steps :
    step policy manager start (batch lock) = some locked ∧
    step policy manager locked (batch pay) = some paid ∧
    step policy listing start (batch listAsset) = some listed := by
  simp only [step,picked.1,picked.2.1,picked.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem refused :
    step policy manager start (batch pay) = none ∧
    step policy manager paid (batch lock) = none ∧
    step policy manager paid (batch pay) = none ∧
    step policy listing listed (batch listAsset) = none ∧
    step policy manager start (batch listAsset) = none ∧
    step policy {manager with controls := {manager.controls with proofAuthority := 2}} locked (batch pay) = none ∧
    step policy {manager with controls := {manager.controls with paused := fun _ => true}} start (batch lock) = none := by
  simp only [step,picked.1,picked.2.1,picked.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem balances :
    keys manager 10 1 = [0,1] ∧ allocated [0,1] locked.cash = 3 * unit ∧
    paid.cash.locked 0 = unit ∧ paid.cash.locked 1 = unit ∧ paid.cash.nextNonce 0 = 2 ∧
    paid.cash.consumed 4 = true ∧ paid.ledger.balance 10 1 = 3 * unit ∧
    paid.ledger.balance 10 2 = unit ∧ paid.ledger.supply 10 = 5 * unit ∧
    listed.ledger.balance 10 2 = unit ∧ listed.entries 5 = some ⟨20,0,2,5,unit⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied := call release (fun _ _ => false)

def history (p : Population) : List (Step p 3) := [.invoke lock,.invoke denied,.invoke pay]

theorem rollback (p : Population) :
    settle manager.registry manager.controls denied.inv.auth locked.cash inbound = none ∧
    Ledger.commit denied.inv.auth locked.ledger denied.inv.ops = locked.ledger ∧
    posted opening (history p) = [batch lock,batch pay] :=
  ⟨rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  change scan _ _ (posted opening _) = _
  simp only [(rollback p).2.2,scan,steps.1,steps.2.1,Option.bind_some]

theorem checked (p : Population) : BridgePosted.Checked policy manager start (history p) paid :=
  BridgePosted.verified ready (replay p).1

theorem registered (p : Population) : BridgePosted.Checked policy listing start
    ([.invoke listAsset] : List (Step p 3)) listed := by
  apply BridgePosted.verified (show Ready listing start from ready)
  have one : posted start.ledger ([.invoke listAsset] : List (Step p 3)) = [batch listAsset] := rfl
  simp only [one,scan,steps.2.2,Option.bind_some]

/-- A second release fits both the key and the ledger. The consumed
    message is what rules it out, even if routed via the other alias. -/
theorem consumed :
    inbound.amount ≤ paid.cash.locked 0 ∧
    settle manager.registry manager.controls allow paid.cash {inbound with route := 0} = none ∧
    (settle manager.registry manager.controls allow paid.cash {inbound with id := 6}).isSome = true :=
  ⟨by decide +kernel,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.2.2.1,Option.bind_none]

/-- Existing local custody cannot pay a listing fee or burn a foreign
    representation when it uses the same coin. -/
theorem guarded :
    BridgePosted.payment listing start 1 (.register 5 20 2 5) = none ∧
    BridgePosted.payment {manager with registry := {manager.registry with
      homeDomain := fun k => if k = 2 then 1 else 0
      key := fun _ => 2}}
      start 1 (.relay ⟨2,3,unit,.send 1 2⟩) = none :=
  ⟨rfl,rfl⟩

/-- A self-addressed release and a treasury listing both change local
    state without posting, even when every ledger grant is denied. -/
theorem silent :
    let retire : Call 3 := ⟨1,4,unit,.receive 0 1⟩
    let after := Settlement.record manager.registry locked.cash retire locked.ledger
    settle manager.registry manager.controls (fun _ _ => false) locked.cash retire = some after ∧
    after.ledger = locked.ledger ∧ after.locked 0 = unit ∧ after.consumed 4 = true ∧
    BridgeCustody.Projection.register (fun _ _ => false) start.book true 2 2 10 unit 5 20 2 5 =
      some ⟨opening,fun k => if k = 5 then some ⟨20,2,2,5,unit⟩ else start.entries k⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.BridgePostedExamples

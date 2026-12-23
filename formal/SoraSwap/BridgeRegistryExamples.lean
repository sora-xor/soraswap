/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRegistry

/-!
Two routes use one local asset key. Account 4 pays the listing fee and
sends the asset. Account 5 is both treasury and vault. The governed route
releases part of the reserve after a proof-authority rotation. These
witnesses satisfy the public clauses and assume no remote proof format.
-/
namespace SoraSwap.BridgeRegistryExamples
open BridgePublic
open Ledger (Asset)

def balances (sender vault recipient : Int) (coin : Asset) (who : Fin 7) : Int :=
  if coin ≠ 100 then 0
  else if who = 4 then sender else if who = 5 then vault else if who = 6 then recipient else 0

def deployed : View 7 where
  owner := 0
  guardian := 1
  proof := 2
  registry := 1
  treasury := 5
  feeAsset := 100
  fee := 2
  hasAsset := fun _ => false
  asset := fun _ => 100
  home := fun _ => 0
  registrant := fun _ => 5
  hasRegistrant := fun _ => false
  charged := fun _ => 0
  bound := fun _ => false
  vault := fun _ => 5
  locked := fun _ => 0
  paused := fun _ => 0
  existsRoute := fun _ => false
  key := id
  routeOwner := fun _ => 0
  remote := fun _ => 0
  coin := fun _ => 100
  custody := fun _ => 5
  enabled := fun _ => 0
  governed := fun _ => 0
  message := id
  nextNonce := fun _ => 1
  sent := fun _ => false
  path := id
  sender := fun _ => 5
  destination := id
  amount := fun _ => 0
  nonce := fun _ => 0
  status := fun _ => 0
  consumed := fun _ => 0
  balance := balances 15 0 0
  supply := fun coin => if coin = 100 then 15 else 0

def initial : View 7 := { deployed with registry := 0, proof := 0, fee := 0 }

def listed : View 7 :=
  { deployed with
    hasAsset := fun k => k == 7
    hasRegistrant := fun k => k == 7
    registrant := fun k => if k = 7 then 4 else 5
    charged := fun k => if k = 7 then 2 else 0
    balance := balances 13 2 0 }

def assigned : View 7 := { listed with bound := fun k => k == 7 }

def opened : View 7 :=
  { assigned with
    existsRoute := fun r => r == 10
    key := fun r => if r = 10 then 7 else r
    routeOwner := fun r => if r = 10 then 4 else 0
    remote := fun r => if r = 10 then 1 else 0
    enabled := fun r => if r = 10 then 1 else 0 }

def shared : View 7 :=
  { opened with
    existsRoute := fun r => r == 11 || opened.existsRoute r
    key := fun r => if r = 11 then 7 else opened.key r
    routeOwner := fun r => if r = 11 then 2 else opened.routeOwner r
    remote := fun r => if r = 11 then 2 else opened.remote r
    enabled := fun r => if r = 11 then 1 else opened.enabled r
    governed := fun r => if r = 11 then 1 else 0
    message := fun r => if r = 11 then 80 else r }

def funded : View 7 :=
  { shared with
    sent := fun i => i == 20
    path := fun i => if i = 20 then 10 else i
    sender := fun i => if i = 20 then 4 else 5
    destination := fun i => if i = 20 then 21 else i
    nonce := fun i => if i = 20 then 1 else 0
    amount := fun i => if i = 20 then 10 else 0
    status := fun i => if i = 20 then 1 else 0
    nextNonce := fun r => if r = 10 then 2 else 1
    locked := fun k => if k = 7 then 10 else 0
    balance := balances 3 12 0 }

def paused : View 7 :=
  { funded with enabled := fun r => if r = 10 then 0 else funded.enabled r }

def rotated : View 7 := { paused with proof := 3 }

def released : View 7 :=
  { rotated with
    consumed := fun i => if i = 30 then 1 else 0
    locked := fun k => if k = 7 then 6 else 0
    balance := balances 3 8 4 }

theorem init : Init initial deployed 0 100 5 2 2 1 := by
  constructor <;> simp [initial, deployed]

theorem register : Register deployed listed 4 7 100 0 28 := by
  constructor
  case toPermanent => constructor <;> simp [listed, deployed]
  case balances =>
    rw [forall_comm]
    intro coin
    by_cases h : coin = 100
    · subst coin; decide
    · simp [listed, deployed, balances, h]
  all_goals first | rfl | decide | simp +contextual [listed, deployed]

theorem bind : BridgePublic.Bind listed assigned 4 7 5 := by
  constructor
  case toPermanent => constructor <;> simp [assigned, listed, deployed]
  all_goals first | rfl | decide | simp +contextual [assigned, listed, deployed]

theorem activate : Activate assigned opened 4 10 7 1 := by
  constructor
  case toPermanent => constructor <;> simp [opened, assigned, listed, deployed]
  all_goals first | rfl | decide | simp +contextual [opened, assigned, listed, deployed]

theorem govern : Govern opened shared 2 80 11 7 2 := by
  constructor
  case toPermanent => constructor <;> simp [shared, opened, assigned, listed, deployed]
  all_goals first | rfl | decide | simp +contextual [shared, opened]

theorem send : Send shared funded 4 10 20 21 10 1 := by
  constructor
  case toPermanent => constructor <;> simp [funded, shared, opened, assigned, listed, deployed]
  case balances =>
    rw [forall_comm]
    intro coin
    by_cases h : coin = 100
    · subst coin; decide
    · simp [funded, shared, opened, assigned, listed, deployed, balances, h]
  all_goals first | rfl | decide | simp +contextual [funded, shared, opened, assigned, listed, deployed]

theorem pause : Pause funded paused 4 10 := by
  constructor
  case toPermanent => constructor <;> simp [paused]
  all_goals first | rfl | decide | simp +contextual [paused]

theorem rotate : Rotate paused rotated 0 3 := by
  constructor
  case toPermanent => constructor <;> simp [rotated]
  all_goals simp [rotated, paused, funded, shared, opened, assigned, listed, deployed]

theorem receive : Receive rotated released 3 11 30 6 4 := by
  constructor
  case toPermanent =>
    constructor <;> simp [released, rotated, paused, funded, shared, opened, assigned, listed, deployed]
  case balances =>
    rw [forall_comm]
    intro coin
    by_cases h : coin = 100
    · subst coin; decide
    · simp [released, rotated, paused, funded, shared, opened, assigned, listed, deployed, balances, h]
  all_goals first | rfl | decide | simp +contextual [released, rotated, paused, funded, shared,
    opened, assigned, listed, deployed]

def events : List (Event 7) :=
  [.register 4 7 100 0 28, .bind 4 7 5, .activate 4 10 7 1, .govern 2 80 11 7 2,
   .send 4 10 20 21 10 1, .pause 4 10, .rotate 0 3, .receive 3 11 30 6 4]

theorem history : Trace deployed events released := by
  exact .cons (.register register) (.cons (.bind bind) (.cons (.activate activate)
    (.cons (.govern govern) (.cons (.send send) (.cons (.pause pause)
    (.cons (.rotate rotate) (.cons (.receive receive) .nil)))))))

theorem reachable :
    Init initial deployed 0 100 5 2 2 1 ∧ Trace deployed events released ∧ Ready released ∧
    Linked released 10 ∧ Linked released 11 ∧ released.key 10 = released.key 11 ∧
    released.custody 10 = released.custody 11 ∧ released.routeOwner 11 = 2 ∧ released.proof = 3 ∧
    released.nextNonce 10 = 2 ∧ released.nextNonce 11 = 1 ∧ released.consumed 30 = 1 ∧
    released.locked 7 = 6 ∧ released.balance 100 4 = 3 ∧ released.balance 100 5 = 8 ∧
    released.balance 100 6 = 4 ∧ released.supply 100 = 15 := by
  have ready := history.ready init.ready
  exact ⟨init, history, ready, ready.linked 10 rfl, ready.linked 11 rfl, by decide⟩

/-- When the vault is itself the recipient, a fresh message consumes the
    remaining reserve with no additional change in balances or supply. -/
def retained : View 7 :=
  { released with
    consumed := fun i => if i = 31 then 1 else released.consumed i
    locked := fun _ => 0 }

theorem vault_recipient : Receive released retained 3 11 31 5 6 := by
  constructor
  case toPermanent => constructor <;> simp [retained, released]
  all_goals first | rfl | decide | simp +contextual [retained, released, rotated, paused,
    funded, shared, opened, assigned, listed, deployed]

theorem reserved_once :
    Trace released [.receive 3 11 31 5 6] retained ∧ Ready retained ∧
    retained.locked 7 = 0 ∧ retained.balance = released.balance ∧
    retained.supply = released.supply ∧ retained.consumed 30 = 1 ∧ retained.consumed 31 = 1 := by
  have step := Step.receive vault_recipient
  exact ⟨.cons step .nil, step.ready reachable.2.2.1, rfl, rfl, rfl, rfl, rfl⟩

theorem rejects_transfer_replay (t : View 7) : ¬ Send funded t 4 11 20 21 1 1 := by
  intro h
  exact h.fresh rfl

theorem rejects_message_replay (t : View 7) : ¬ Receive released t 3 11 30 6 1 := by
  intro h
  have wrong : (1 : Int) = 0 := h.fresh
  contradiction

theorem rejects_paused (t : View 7) : ¬ Receive rotated t 3 10 30 6 4 := by
  intro h
  have wrong : (0 : Int) = 1 := h.active.2
  contradiction

/-- Governing a route is distinct from holding the bridge owner's pause right. -/
theorem rejects_governed_pause (t : View 7) : ¬ Pause released t 2 11 := by
  intro h
  rcases h.operator with owner | ⟨_, localRoute⟩
  · have wrong : (2 : Fin 7) = 0 := owner.trans h.constants.1.1.1.1
    contradiction
  · have governed : t.governed 11 = 1 := (h.routes 11 rfl).1.2
    omega

theorem rejects_former_authority (t : View 7) : ¬ Receive rotated t 2 11 30 6 4 := by
  intro h
  have wrong : (2 : Fin 7) = 3 := h.authorized
  contradiction

/-- The treasury's two fee units cannot be counted as escrow even
    though the vault balance is large enough for a seven-unit transfer. -/
theorem rejects_fee_spend (t : View 7) :
    7 ≤ released.balance 100 5 ∧ ¬ Receive released t 3 11 31 6 7 := by
  refine ⟨by decide, ?_⟩
  intro h
  have key : t.key 11 = 7 := (h.routes 11 rfl).1.1.1.1.1.1.2
  have home : t.home 7 = 0 := (h.listed 7 rfl).1.2
  have impossible : (7 : Int) ≤ 6 := h.cap (by rw [key, home])
  omega

end SoraSwap.BridgeRegistryExamples

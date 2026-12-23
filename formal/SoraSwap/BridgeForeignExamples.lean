/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeBatch
import SoraSwap.BridgeRegistryExamples

/-!
Asset 100 pays the listing fee. Asset 101 has a foreign home and its
burn and mint affect a partition omitted from the balance query. The
host sees both payments. Their supply effects are visible in both views.
-/
namespace SoraSwap.BridgeForeignExamples
open BridgePublic

def supplies (amount : Int) (coin : Ledger.Asset) : Int :=
  if coin = 101 then amount else BridgeRegistryExamples.deployed.supply coin

def initial : View 7 := { BridgeRegistryExamples.initial with supply := supplies 12 }

def deployed : View 7 := { BridgeRegistryExamples.deployed with supply := supplies 12 }

def listed : View 7 :=
  { BridgeRegistryExamples.listed with
    asset := fun k => if k = 7 then 101 else 100
    home := fun k => if k = 7 then 1 else 0
    supply := supplies 12 }

def assigned : View 7 := { listed with bound := fun k => k == 7 }

def opened : View 7 :=
  { assigned with
    existsRoute := fun r => r == 10
    key := fun r => if r = 10 then 7 else r
    coin := fun r => if r = 10 then 101 else 100
    routeOwner := fun r => if r = 10 then 4 else 0
    remote := fun r => if r = 10 then 1 else 0
    enabled := fun r => if r = 10 then 1 else 0 }

def burned : View 7 :=
  { opened with
    sent := fun i => i == 20
    path := fun i => if i = 20 then 10 else i
    sender := fun i => if i = 20 then 4 else 5
    destination := fun i => if i = 20 then 21 else i
    nonce := fun i => if i = 20 then 1 else 0
    amount := fun i => if i = 20 then 10 else 0
    status := fun i => if i = 20 then 1 else 0
    nextNonce := fun r => if r = 10 then 2 else 1
    supply := supplies 2 }

def minted : View 7 :=
  { burned with
    consumed := fun i => if i = 30 then 1 else 0
    supply := supplies 6 }

theorem init : Init initial deployed 0 100 5 2 2 1 := by
  constructor <;> simp [initial,deployed,BridgeRegistryExamples.initial,BridgeRegistryExamples.deployed]

theorem register : Register deployed listed 4 7 101 1 28 := by
  constructor
  case toPermanent =>
    constructor <;> simp [listed,deployed,BridgeRegistryExamples.listed,BridgeRegistryExamples.deployed]
  case balances => exact BridgeRegistryExamples.register.balances
  all_goals first | rfl | decide | simp +contextual [listed,deployed,BridgeRegistryExamples.listed,
    BridgeRegistryExamples.deployed]

theorem bind : BridgePublic.Bind listed assigned 4 7 5 := by
  constructor
  case toPermanent =>
    constructor <;> simp [assigned,listed,BridgeRegistryExamples.listed,BridgeRegistryExamples.deployed]
  all_goals first | rfl | decide | simp +contextual [assigned,listed,BridgeRegistryExamples.listed,
    BridgeRegistryExamples.deployed]

theorem activate : Activate assigned opened 4 10 7 1 := by
  constructor
  case toPermanent =>
    constructor <;> simp [opened,assigned,listed,BridgeRegistryExamples.listed,BridgeRegistryExamples.deployed]
  all_goals first | rfl | decide | simp +contextual [opened,assigned,listed,
    BridgeRegistryExamples.listed,BridgeRegistryExamples.deployed]

theorem send : Send opened burned 4 10 20 21 10 1 := by
  constructor
  case toPermanent =>
    constructor <;> simp [burned,opened,assigned,listed,BridgeRegistryExamples.listed,
      BridgeRegistryExamples.deployed]
  case balances => exact fun _ _ => .inr ⟨by decide,rfl⟩
  case supplies =>
    intro coin
    by_cases same : coin = 101 <;> simp [burned,opened,assigned,listed,supplies,same]
  all_goals first | rfl | decide | simp +contextual [burned,opened,assigned,listed,
    BridgeRegistryExamples.listed,BridgeRegistryExamples.deployed]

theorem receive : Receive burned minted 2 10 30 6 4 := by
  constructor
  case toPermanent =>
    constructor <;> simp [minted,burned,opened,assigned,listed,BridgeRegistryExamples.listed,
      BridgeRegistryExamples.deployed]
  case balances => exact fun _ _ => .inr ⟨by decide,rfl⟩
  case supplies =>
    intro coin
    by_cases same : coin = 101 <;> simp [minted,burned,opened,assigned,listed,supplies,same]
  all_goals first | rfl | decide | simp +contextual [minted,burned,opened,assigned,listed,
    BridgeRegistryExamples.listed,BridgeRegistryExamples.deployed]

def events : List (Event 7) :=
  [.register 4 7 101 1 28, .bind 4 7 5, .activate 4 10 7 1,
   .send 4 10 20 21 10 1, .receive 2 10 30 6 4]

theorem history : Trace deployed events minted :=
  .cons (.register register) (.cons (.bind bind) (.cons (.activate activate)
    (.cons (.send send) (.cons (.receive receive) .nil))))

theorem reachable :
    Init initial deployed 0 100 5 2 2 1 ∧ Trace deployed events minted ∧ Ready minted ∧
    minted.home 7 = 1 ∧ opened.supply 101 = 12 ∧ burned.supply 101 = 2 ∧ minted.supply 101 = 6 ∧
    burned.balance = opened.balance ∧ minted.balance = burned.balance ∧
    opened.locked 7 = 0 ∧ burned.locked 7 = 0 ∧ minted.locked 7 = 0 ∧
    minted.sent 20 = true ∧ minted.consumed 30 = 1 := by
  exact ⟨init,history,history.ready init.ready,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def host : Ledger.State 7 where
  policy coin := if coin = 101 then .unlimited else if coin = 100 then .closed else .absent
  supply coin := (deployed.supply coin).toNat
  balance coin who := if coin = 101 ∧ who = 4 then 12 else (deployed.balance coin who).toNat

def admit (canMint : Bool) : Ledger.Admit 7 := fun _ op =>
  match op.action with
  | .transfer a b q => decide (op.asset = 100 ∧ a = 4 ∧ b = 5 ∧ q = 2)
  | .burn a q => decide (op.asset = 101 ∧ a = 4 ∧ q = 10)
  | .mint a q => canMint && decide (op.asset = 101 ∧ a = 6 ∧ q = 4)
  | .registerOnce => false

def paid := Ledger.commit (admit true) host (events.filterMap minted.queue)

theorem queue : events.filterMap minted.queue =
    [⟨100,.transfer 4 5 2⟩,⟨101,.burn 4 10⟩,⟨101,.mint 6 4⟩] := by
  rfl

theorem ran : Ledger.run (admit true) host (events.filterMap minted.queue) = some paid := by
  rfl

theorem host_backed : Ledger.Backed host := by
  intro coin
  by_cases fee : coin = 100
  · subst coin; decide
  by_cases asset : coin = 101
  · subst coin; decide
  simp [host,deployed,supplies,BridgeRegistryExamples.deployed,BridgeRegistryExamples.balances,fee,asset]
  decide

theorem committed :
    Ledger.Backed paid ∧ paid.balance 100 4 = 13 ∧ paid.balance 100 5 = 2 ∧
    paid.balance 101 4 = 2 ∧ paid.balance 101 6 = 4 ∧ paid.balance 101 5 = 0 ∧
    paid.supply 101 = 6 := by
  exact ⟨Ledger.batch_preserves _ _ host_backed,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- One and the same visibility log reconciles both hidden balances, the
    visible fee payment and the circulating supply change. -/
theorem reconciled :
    ∃ log : List (Event 7 × Bool), log.map Prod.fst = events ∧
    (log.map (minted.unseen 4 101)).sum = -10 ∧
    (log.map (minted.unseen 6 101)).sum = 4 ∧
    (log.map (minted.unseen 5 100)).sum = 0 ∧
    (paid.supply 101 : Int) - host.supply 101 = minted.supply 101 - deployed.supply 101 := by
  obtain ⟨log,order,matchAll⟩ := history.batch init.ready ran
  have sender : (2 : Int) - 12 = 0 - 0 + (log.map (minted.unseen 4 101)).sum := (matchAll 4 101).1
  have dst : (4 : Int) - 0 = 0 - 0 + (log.map (minted.unseen 6 101)).sum := (matchAll 6 101).1
  have fee : (2 : Int) - 0 = 2 - 0 + (log.map (minted.unseen 5 100)).sum := (matchAll 5 100).1
  exact ⟨log,order,by omega,by omega,by omega,(matchAll 4 101).2⟩

/-- Denying the last mint discards the preceding, individually accepted
    fee and burn. The host commits the opening supply and balances. -/
theorem denied_mint :
    (∃ pending, Ledger.run (admit false) host ((events.filterMap minted.queue).take 2) = some pending ∧
      pending.balance 100 5 = 2 ∧ pending.balance 101 4 = 2 ∧ pending.supply 101 = 2) ∧
    Ledger.run (admit false) host (events.filterMap minted.queue) = none ∧
    Ledger.commit (admit false) host (events.filterMap minted.queue) = host := by
  exact ⟨⟨Ledger.commit (admit false) host ((events.filterMap minted.queue).take 2),
          rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem rejects_sender_as_authority (t : View 7) : ¬ Receive burned t 4 10 30 6 4 := by
  intro h
  have wrong : (4 : Fin 7) = 2 := h.authorized
  contradiction

end SoraSwap.BridgeForeignExamples

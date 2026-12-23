/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmCustody
import SoraSwap.DlmmLegBacking

/-! Native balances at an interior DLMM payment. Both pool assets
are protected over the entire finite wallet domain, even at an idle
wallet. Forwarding is charged to the exact leg still outstanding. -/
namespace DlmmNativeLegs
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged selected)
open MultiSigner (Step ledger events Call)
open PostedHistory (Batch batch)
open CodeC10Privacy (Packet Channel)
open CodeC10ReturnAccess (Source)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open NativeC10DlmmRead (readAll)
open NativeC10DlmmReceipt (Settlement)
open LiquidityPosted (Manager State Ready)
open CodeC10DlmmWitness (Frame trusted project privateBytes)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmSequence (Bundle Audited assumeRoots Entry verify)
open DlmmReturn (Notice)
open DlmmVerify (Observation)
open DlmmSeries (principal)
open NativeScope (Scope track Exact Slice Settled)
open WriterCredentials (output outputs Confidential)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts pre post : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {sources : List Source} {c : Manager n} {s z : State n} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)}
  {raw : Bytes} {extra : List String} {db : StatePoint.Store} {fs : List Frame}
  {names : Names} {books : List Bundle} {ks : List StateCell.Codec}
  {os : List (Observation n)} {rs : List (Notice n)} {l : Iroha.Ledger}
  {i j k : Nat} {a t : State n} {o : Observation n} {r : Notice n} {x : Call n}
  {u : StatePoint.Store} {f : Frame} {b : Bundle} {codec : StateCell.Codec}

def assets (c : Manager n) := [c.pool.market.asset true,c.pool.market.asset false]
def scope (c : Manager n) : Scope n := NativeScope.complete (assets c)

theorem listed (c : Manager n) (side : Bool) : c.pool.market.asset side ∈ assets c := by
  cases side <;> simp [assets]

theorem all (c : Manager n) (bs : List (Batch n))
    (q : Fin n) (side : Bool) :
    (c.pool.market.asset side,q) ∈ (track bs (scope c)).wallets :=
  List.mem_append_right _ (NativeScope.allWallets (listed c side) q)

def balance (m : Layout n) (c : Manager n) (l : Iroha.Ledger) (side : Bool) (q : Fin n) :=
  l.amount (m.key (c.pool.market.asset side) q)

structure Balances (names : Names) (m : Layout n) (c : Manager n) (a t : State n)
    (u : StatePoint.Store) (f : Frame) (b : Bundle) (codec : StateCell.Codec)
    (o : Observation n) (x : Call n) (r : Notice n) (k : Nat) (l : Iroha.Ledger) : Prop where
  supply : ∀ side, let coin := c.pool.market.asset side
    l.supply (m.id coin) = a.ledger.supply coin ∧
    l.spec (m.id coin) = m.visible coin (a.ledger.policy coin)
  vault : ∀ side, DlmmLegBacking.Evidence names c a t u f b codec o x k side
    (balance m c l side c.pool.market.vault) (l.supply (m.id (c.pool.market.asset side)))
  ordinary : ∀ side q, DlmmLegs.Ordinary c r q →
    let coin := c.pool.market.asset side
    balance m c l side q =
      (DlmmLegBalances.endpoint a t q coin (x.inv.ops.take k)).ledger.balance coin q
  actor : ∀ side, let coin := c.pool.market.asset side
    let mid := balance m c l side r.actor
    a.ledger.balance coin r.actor - mid ≤ r.terms.cap side ∧
      (coin ∈ DlmmLegs.coins r.actor (x.inv.ops.take k) →
        r.terms.floor side ≤ mid - a.ledger.balance coin r.actor)
  bystander : ∀ side q, q ≠ c.pool.router → q ≠ c.pool.market.vault → q ≠ r.actor →
    balance m c l side q = a.ledger.balance (c.pool.market.asset side) q
  forwarding : DlmmGross.routed r →
    (∃ side amount minimum, DlmmForwarding.Route c x r side amount minimum) ∧
    ∀ side, let coin := c.pool.market.asset side
      let extra := DlmmForwarding.inFlight c.pool.market.asset r coin k
      balance m c l side c.pool.router = a.ledger.balance coin c.pool.router + extra ∧
      extra ≤ DlmmGross.forwarded c.pool.market.asset r coin ∧
      FundingLedger.required (x.inv.ops.take k) (.balance coin c.pool.router) = 0

theorem balances (entry : Entry names c a t u f b codec o x r)
    (same : Exact m (track bs (scope c)) (FundingLedger.book a.ledger (x.inv.ops.take k)) l) :
    Balances names m c a t u f b codec o x r k l := by
  have paid := entry.paid
  have transfer : DlmmLegs.Transfers (x.inv.ops.take k) :=
    fun op hit => DlmmLegs.transfers paid op (List.mem_of_mem_take hit)
  have flat := DlmmLegBalances.unchanged transfer a.ledger
  have supply (side : Bool) :=
    same.supply (c.pool.market.asset side) (List.mem_append_right _ (listed c side))
  have wallet (side : Bool) (q : Fin n) : balance m c l side q =
      (FundingLedger.book a.ledger (x.inv.ops.take k)).balance (c.pool.market.asset side) q :=
    same.balance _ q (all c bs q side)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro side
    dsimp only
    rw [supply,flat.1,same.definitions,flat.2]
    exact ⟨rfl,rfl⟩
  · intro side
    rw [wallet,supply]
    exact DlmmLegBacking.atLeg entry k side
  · intro side q role
    exact (wallet side q).trans (DlmmLegBalances.ordinary paid role _ k)
  · intro side
    dsimp only
    rw [wallet]
    exact DlmmLegBalances.actor paid side k
  · intro side q router pool user
    exact (wallet side q).trans (DlmmLegBalances.other paid router pool user _ k)
  · intro via
    exact ⟨DlmmForwarding.ordered paid via,fun side =>
      ⟨(wallet side _).trans (DlmmForwarding.balance paid via _ k),
        DlmmForwarding.bounded paid via _ k,DlmmForwarding.required paid via _ k⟩⟩

open Lean in
run_elab do
  for name in #[`DlmmNativeLegs.listed,
      `DlmmNativeLegs.all,
      `DlmmNativeLegs.balances] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmNativeLegs

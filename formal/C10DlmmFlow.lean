/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmLegs
import C10NativeCushion

/-! Every linked DLMM history admits an accounting that keeps fees
and refunds separate. A stronger check prevents any temporary use of
the pool or router's principal balances by auxiliary events. -/
namespace DlmmFlow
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
open NativeLegs (Movement incoming outgoing)
open DlmmNativeLegs (balance)
open DlmmLegBacking (Evidence)

def custodians (c : Manager n) : Scope n :=
  ⟨[],[true,false].flatMap fun side => [(c.pool.market.asset side,c.pool.market.vault),
    (c.pool.market.asset side,c.pool.router)]⟩

def expected (c : Manager n) (a t : State n) (x : Call n) (r : Notice n)
    (k : Nat) (side : Bool) (q : Fin n) :=
  let coin := c.pool.market.asset side
  if q = c.pool.router ∧ DlmmGross.routed r then
    a.ledger.balance coin q + DlmmForwarding.inFlight c.pool.market.asset r coin k
  else
    (DlmmLegBalances.endpoint a t q coin (x.inv.ops.take k)).ledger.balance coin q

def amount (a : State n) (x : Call n) (k : Nat) :=
  FundingLedger.book a.ledger (x.inv.ops.take k)

theorem predicted {d : PostedHistory.Policy n} (paid : DlmmPayment.Paid d c a t x r) (k : Nat)
    (side : Bool) (q : Fin n) :
    (amount a x k).balance (c.pool.market.asset side) q = expected c a t x r k side q := by
  dsimp only [expected,amount]
  split
  · rename_i h
    obtain ⟨rfl,via⟩ := h
    exact DlmmForwarding.balance paid via _ k
  · rename_i miss
    apply DlmmLegBalances.ordinary paid
    by_cases away : q = c.pool.router
    · exact .inr (.inr (.inr (Bool.eq_false_iff.mpr fun on => miss ⟨away,on⟩)))
    · exact .inl away

structure Attribution (m : Layout n) (c : Manager n) (a t : State n)
    (x : Call n) (r : Notice n) (k : Nat) (l : Iroha.Ledger) (pre : List Tagged) : Prop where
  accounting : Movement m (amount a x k) l pre
  supply : ∀ side, let coin := c.pool.market.asset side
    l.supply (m.id coin) + Iroha.burnedBy (m.id coin) (NativePosting.extras pre) =
      c.pool.market.initial.supply coin
  wallets : ∀ side q, let key := m.key (c.pool.market.asset side) q
    l.amount key + outgoing key pre = expected c a t x r k side q + incoming key pre
  authorized : ∀ side, let coin := c.pool.market.asset side
    let key := m.key coin r.actor
    a.ledger.balance coin r.actor + incoming key pre ≤
      l.amount key + outgoing key pre + r.terms.cap side
  isolated : ∀ side q, q ≠ r.actor → q ≠ c.pool.market.vault → q ≠ c.pool.router →
    let coin := c.pool.market.asset side
    let key := m.key coin q
    l.amount key + outgoing key pre = a.ledger.balance coin q + incoming key pre

theorem attributed (entry : Entry names c a t u f b codec o x r)
    (move : Movement m (amount a x k) l pre) : Attribution m c a t x r k l pre := by
  have paid := entry.paid
  refine ⟨move,?_,?_,?_,?_⟩
  · intro side
    dsimp only
    have unchanged := DlmmLegBalances.unchanged (xs := x.inv.ops.take k)
      (fun op hit => DlmmLegs.transfers paid op (List.mem_of_mem_take hit)) a.ledger
    rw [move.supply,amount,unchanged.1]
    exact (DlmmLegBacking.backed paid.prior side).supply
  · intro side q
    dsimp only
    rw [move.balance,predicted paid]
  · intro side
    dsimp only
    have cap := (DlmmLegBalances.actor paid side k).1
    rw [move.balance,amount]
    omega
  · intro side q user pool router
    dsimp only
    rw [move.balance,amount,DlmmLegBalances.other paid router pool user]

def Protected (names : Names) (m : Layout n) (c : Manager n)
    (a t : State n) (u : StatePoint.Store) (f : Frame) (b : Bundle)
    (codec : StateCell.Codec) (o : Observation n) (x : Call n) (r : Notice n)
    (k : Nat) (l : Iroha.Ledger) :=
  (∀ side, let coin := c.pool.market.asset side
    let vault := c.pool.market.vault
    let held := (amount a x k).balance coin vault
    Evidence names c a t u f b codec o x k side held ((amount a x k).supply coin) ∧
      held ≤ l.amount (m.key coin vault)) ∧
  (DlmmGross.routed r → ∀ side, let coin := c.pool.market.asset side
    a.ledger.balance coin c.pool.router + DlmmForwarding.inFlight c.pool.market.asset r coin k ≤
      balance m c l side c.pool.router)

theorem guarded (entry : Entry names c a t u f b codec o x r)
    (move : Movement m (amount a x k) l pre) (eq : ts = pre ++ post)
    (ok : NativeCushion.check m (custodians c) ts) :
    Protected names m c a t u f b codec o x r k l := by
  have lower (side : Bool) (q : Fin n) (hit : q = c.pool.market.vault ∨ q = c.pool.router) :=
    (NativeCushion.lower move (c.pool.market.asset side) q).mpr
      (NativeCushion.checked.mp ok pre post eq _ _ (List.mem_flatMap.mpr
        ⟨side,by cases side <;> simp,by simp [hit]⟩))
  constructor
  · intro side
    exact ⟨DlmmLegBacking.atLeg entry k side,lower side _ (.inl rfl)⟩
  · intro via side
    dsimp only
    rw [← DlmmForwarding.balance entry.paid via _ k]
    exact lower side _ (.inr rfl)

open Lean in
run_elab do
  for name in #[`DlmmFlow.predicted,
      `DlmmFlow.attributed,
      `DlmmFlow.guarded] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmFlow

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgePayout
import SoraSwap.BridgeRetirementBatch

/-! A joint offline review. An independent authority must authenticate
the ordered mandates and the selected observations. Intervening reach
preserves replay evidence but need not preserve unrelated balances.

The local review knows XOR only by its index and never sees the native
asset. Each release here is stated in its own route's asset. Comparing the
native debits with the XOR reserves takes a premise that every mandated
route pays the same coin. `NativeBridgeSteps.assets` proves that premise. -/
namespace SoraSwap.NativeBridgeBatch
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgePayout (Release History)
open BridgeRetirement (Item Permit Book Trace)
open BridgeClaims (units)
set_option Elab.async false
variable {P : Type} {n : Nat}

structure Mandate (n : Nat) where
  permit : Permit n
  escrow : AccountId
  beneficiary : AccountId
  sink : Option AccountId

abbrev Mandate.network (m : Mandate n) := m.permit.payout.network

structure Observation (P : Type) (n : Nat) where
  prior : World (State P)
  later : World (State P)
  item : Item n

inductive Captured (e : Env P) :
    World (State P) → List (Observation P n) → World (State P) → Prop where
  | nil {w v : World (State P)} (gap : Reach e w v) : Captured e w [] v
  | cons {w v : World (State P)} {o : Observation P n} {os : List (Observation P n)}
      (gap : Reach e w o.prior)
      (pay : Release e o.prior o.item.paid o.later)
      (rest : Captured e o.later os v) : Captured e w (o :: os) v

def keyed : Table Nat Rev → Bool
  | [] => true
  | (k,_) :: rest => (Table.get rest k).isNone && keyed rest

theorem keyed_iff (rs : Table Nat Rev) : keyed rs = true ↔ Table.Keyed rs := by
  induction rs with
  | nil => simp [keyed,Table.Keyed]
  | cons h rest ih => cases h; simp [keyed,Table.Keyed,ih]

def receivers (e : Env P) (o : Observation P n) :=
  let x := o.item.paid
  let a := o.prior
  let fee := min x.fee x.gross
  match e.classify a.fam.pol a.ledger x.recipient with
  | some (.creditable target _) => some (target,if fee = 0 then none else a.fam.feeSink)
  | _ => none

def bind (e : Env P) (m : Mandate n) (o : Observation P n) :=
  match o.prior.fam.routes.get o.item.paid.network with
  | none => false
  | some t => keyed t.revs && decide (t.escrow = m.escrow ∧
      receivers e o = some (m.beneficiary,m.sink))

def matchesAll (e : Env P) : List (Mandate n) → List (Observation P n) → Bool
  | [],[] => true
  | m :: ms,o :: os => bind e m o && matchesAll e ms os
  | _,_ => false

def review (e : Env P) (c : Settlement.Registry n) (xor : SoraSwap.Ledger.Asset)
    (s : Book n) (ms : List (Mandate n)) (os : List (Observation P n)) :=
  if matchesAll e ms os then
    BridgeRetirement.review (Settlement.settle c) c xor s (ms.map Mandate.permit) (os.map Observation.item)
  else (s,false)

variable {e : Env P} {w v u : World (State P)} {m : Mandate n} {o : Observation P n}
  {ms : List (Mandate n)} {os : List (Observation P n)} {c : Settlement.Registry n}
  {xor : SoraSwap.Ledger.Asset} {s t : Book n}

theorem Captured.history (h : Captured e w os v) :
    History e w ((os.map Observation.item).map Item.paid) v := by
  induction h with
  | nil gap => exact .nil gap
  | cons gap pay _ ih => exact .cons gap pay ih

theorem Captured.release (h : Captured e w os v) (mem : o ∈ os) :
    Release e o.prior o.item.paid o.later := by
  induction h with
  | nil => contradiction
  | cons _ pay _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact pay
    · exact ih rest

theorem aligned (ok : matchesAll e ms os = true) :
    ms.length = os.length ∧ ∀ pair ∈ ms.zip os, bind e pair.1 pair.2 = true := by
  induction ms generalizing os with
  | nil => cases os <;> simp_all [matchesAll]
  | cons a l ih =>
    cases os with
    | nil => simp [matchesAll] at ok
    | cons b r =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len,safe⟩ := ih (os := r) rest
      refine ⟨by simp [len],?_⟩
      intro pair mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact first
      · exact safe _ tail

theorem binding (ok : bind e m o = true) :
    ∃ t, o.prior.fam.routes.get o.item.paid.network = some t ∧ Table.Keyed t.revs ∧
      t.escrow = m.escrow ∧ receivers e o = some (m.beneficiary,m.sink) := by
  unfold bind at ok
  split at ok
  · contradiction
  · rename_i route read
    simp only [Bool.and_eq_true,keyed_iff,decide_eq_true_eq] at ok
    exact ⟨route,read,ok⟩

theorem accepted : review e c xor s ms os = (t,true) ↔
    matchesAll e ms os = true ∧ BridgeRetirement.run (Settlement.settle c) c xor s
      (ms.map Mandate.permit) (os.map Observation.item) = some t := by
  unfold review
  split <;> simp_all [BridgeRetirement.reviewed]

theorem retained (fail : review e c xor s ms os = (t,false)) : t = s := by
  unfold review at fail
  split at fail
  · exact (BridgeRetirement.refused.mp fail).1
  · exact (Prod.mk.inj fail).1.symm

def Paid (e : Env P) (m : Mandate n) (o : Observation P n) :=
  let x := m.permit.payout
  let fee := min x.fee x.gross
  let cs := credits m.beneficiary (x.gross - fee) m.sink fee
  ∃ reg,
    let created := if 0 < x.gross - fee ∧ reg = false then some m.beneficiary else none
    e.classify o.prior.fam.pol o.prior.ledger x.recipient = some (.creditable m.beneficiary reg) ∧
    m.sink = (if fee = 0 then none else o.prior.fam.feeSink) ∧
    (fee ≠ 0 → m.sink ≠ none) ∧
    (cs.map fun credit => credit.2 * Sccp.unit).sum = units x ∧
    PaidAll e o.prior.authz m.network m.escrow cs o.prior.fam.pol
      (withAccounts o.prior.ledger (newAccount (.release created x.gross cs))) o.later.fam.pol o.later.ledger

theorem paid (pay : Release e o.prior o.item.paid o.later)
    (ok : bind e m o = true) (same : m.permit.payout = o.item.paid) : Paid e m o := by
  obtain ⟨t,table,_,owner,recipients⟩ := binding ok
  obtain ⟨r,a,reg,get,who,hasSink,_,total,paidAll⟩ := pay.payment
  have eq := Option.some.inj (get.symm.trans table)
  subst r
  simp only [receivers,who,Option.some.injEq,Prod.mk.injEq] at recipients
  obtain ⟨target,sink⟩ := recipients
  unfold Paid Mandate.network
  rw [same,← owner,← target,← sink]
  exact ⟨reg,who,rfl,hasSink,total,paidAll⟩

structure Evidence (e : Env P) (c : Settlement.Registry n) (xor : SoraSwap.Ledger.Asset)
    (v : World (State P)) (m : Mandate n) (o : Observation P n) : Prop where
  localCall : BridgeRetirement.assigned c xor m.permit o.item = true
  only : Settlement.operation c o.item.call = none
  approved : m.permit.authority = o.item.controls.proofAuthority
  actual : Release e o.prior m.permit.payout o.later
  credited : Paid e m o
  face : m.permit.payout.gross ≤ m.permit.payout.face
  escrow : o.later.ledger.amount ⟨m.escrow,e.asset m.network,.global⟩ + units m.permit.payout =
      o.prior.ledger.amount ⟨m.escrow,e.asset m.network,.global⟩
  backing : ∃ a b, o.prior.fam.routes.get m.permit.payout.network = some a ∧
    o.later.fam.routes.get m.permit.payout.network = some b ∧
    a.escrow = m.escrow ∧ b.escrow = m.escrow ∧
    Sccp.backing b + m.permit.payout.gross = Sccp.backing a
  supply : o.later.ledger.supply = o.prior.ledger.supply
  terminal : v.fam.inbound m.permit.payout.burn = some (NativeBridgePayout.record m.permit.payout)
  once : ∀ u z, Reach e v u → ¬ NativeSettlement.Attempt e u m.permit.payout.burn z

theorem zipped (mem : (m,o) ∈ ms.zip os) :
    o ∈ os ∧ (m.permit,o.item) ∈ (ms.map Mandate.permit).zip (os.map Observation.item) := by
  induction ms generalizing os with
  | nil => simp at mem
  | cons a ps ih =>
    cases os with
    | nil => simp at mem
    | cons b xs =>
      rcases List.mem_cons.mp mem with eq | rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨List.mem_cons_self,List.mem_cons_self⟩
      · have h := ih rest
        exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2⟩

theorem verified (auth : Captured e w os v) (pass : review e c xor s ms os = (t,true)) :
    ms.length = os.length ∧
    Trace c xor s (ms.map Mandate.permit) (os.map Observation.item) t ∧
    History e w ((ms.map Mandate.permit).map Permit.payout) v ∧
    ∀ m o, (m,o) ∈ ms.zip os → Evidence e c xor v m o := by
  obtain ⟨ok,run⟩ := accepted.mp pass
  have h := BridgeRetirement.trace run
  exact ⟨(aligned ok).1,h,by rw [h.payouts]; exact auth.history,by
    intro m o mem
    obtain ⟨included,hit⟩ := zipped mem
    obtain ⟨matched,approved,none⟩ := h.authorities _ hit
    have same := (BridgeRetirement.assigned_iff.mp matched).1
    have pay := auth.release included
    have checks := (aligned ok).2 _ mem
    obtain ⟨route,get,keyed,owner,_⟩ := binding checks
    obtain ⟨⟨after,get',owner',drop⟩,amount⟩ := pay.debit get keyed
    have seen : o.item.paid ∈ (os.map Observation.item).map Item.paid :=
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,included,rfl⟩,rfl⟩
    refine ⟨matched,none,approved,by rwa [same],paid pay checks same,?_,?_,?_,
      pay.custody.2.2.1,?_,?_⟩
    · rw [same]; exact pay.face
    · rw [Mandate.network,same,← owner]; exact amount
    · rw [same]; exact ⟨_,_,get,get',owner,owner'.trans owner,drop⟩
    · rw [same]; exact auth.history.terminal seen
    · rw [same]; exact fun _ _ gap => auth.history.noReplay seen gap⟩

/-- Sum only the escrow changes of matched releases, all in one coin. Other
reachable calls in the gaps can independently alter balances. -/
def loss (coin : AssetDefId) (m : Mandate n) (o : Observation P n) :=
  let key : Iroha.AssetKey := ⟨m.escrow,coin,.global⟩
  o.prior.ledger.amount key - o.later.ledger.amount key

def debits (coin : AssetDefId) (ms : List (Mandate n)) (os : List (Observation P n)) (k : Nat) :=
  ((ms.zip os).map fun pair =>
    if k = pair.1.permit.key then loss coin pair.1 pair.2 else 0).sum

theorem loss_eq {coin : AssetDefId} (h : Evidence e c xor v m o) (pays : e.asset m.network = coin) :
    loss coin m o = units m.permit.payout := by
  subst coin
  dsimp only [loss]
  rw [← h.escrow,Nat.add_sub_cancel_left]

theorem amounts {coin : AssetDefId} (len : ms.length = os.length)
    (every : ∀ m o, (m,o) ∈ ms.zip os → Evidence e c xor v m o)
    (pays : ∀ m ∈ ms, e.asset m.network = coin) (k : Nat) :
    debits coin ms os k = BridgeRetirement.total (ms.map Mandate.permit) k := by
  induction ms generalizing os with
  | nil => simp [debits,BridgeRetirement.total]
  | cons a ms ih =>
    cases os with
    | nil => simp at len
    | cons b os =>
      have one := loss_eq (every a b List.mem_cons_self) (pays a List.mem_cons_self)
      have tail := ih (os := os) (Nat.succ.inj len)
        (fun _ _ member => every _ _ (List.mem_cons_of_mem _ member))
        (fun _ member => pays _ (List.mem_cons_of_mem _ member))
      change (if k = a.permit.key then loss coin a b else 0) + debits coin ms os k =
        (if k = a.permit.key then units a.permit.payout else 0) +
          BridgeRetirement.total (ms.map Mandate.permit) k
      rw [one,tail]

/-- The premise on the coin is essential. This review alone also accepts a
release from a route that pays another asset, whose XOR debit is zero. -/
theorem reconciled {coin : AssetDefId} (auth : Captured e w os v)
    (pass : review e c xor s ms os = (t,true)) (pays : ∀ m ∈ ms, e.asset m.network = coin) :
    t.cash.ledger = s.cash.ledger ∧
    (∀ k, t.cash.locked k + debits coin ms os k = s.cash.locked k) ∧
    (BridgeRetirement.burned (ms.map Mandate.permit)).Nodup ∧
    (BridgeRetirement.messages (ms.map Mandate.permit)).Nodup := by
  obtain ⟨len,h,_,every⟩ := verified auth pass
  exact ⟨h.cash.1,fun k => by rw [amounts len every pays]; exact h.cash.2.2.2 k,
    h.burns.2.1,h.consumed.2.1⟩

theorem reused {later : List (Observation P n)}
    {more : List (Mandate n)} {other : Settlement.Registry n} {coin : SoraSwap.Ledger.Asset}
    (pass : review e c xor s ms os = (t,true))
    (dup : (∃ i ∈ BridgeRetirement.burned (ms.map Mandate.permit),
        i ∈ BridgeRetirement.burned (more.map Mandate.permit)) ∨
      (∃ i ∈ BridgeRetirement.messages (ms.map Mandate.permit),
        i ∈ BridgeRetirement.messages (more.map Mandate.permit))) :
    review e other coin t more later = (t,false) := by
  unfold review
  split
  · exact BridgeRetirement.replay (accepted.mp pass).2 dup
  · rfl

end SoraSwap.NativeBridgeBatch

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeBatch.keyed_iff,
      `SoraSwap.NativeBridgeBatch.Captured.history,
      `SoraSwap.NativeBridgeBatch.Captured.release,
      `SoraSwap.NativeBridgeBatch.aligned,
      `SoraSwap.NativeBridgeBatch.binding,
      `SoraSwap.NativeBridgeBatch.accepted,
      `SoraSwap.NativeBridgeBatch.retained,
      `SoraSwap.NativeBridgeBatch.paid,
      `SoraSwap.NativeBridgeBatch.zipped,
      `SoraSwap.NativeBridgeBatch.verified,
      `SoraSwap.NativeBridgeBatch.loss_eq,
      `SoraSwap.NativeBridgeBatch.amounts,
      `SoraSwap.NativeBridgeBatch.reconciled,
      `SoraSwap.NativeBridgeBatch.reused] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Settlement

/-!
SccpBridge listing payments and local custody across keys. Assume valid
lookup of the configured listing fee, route, home domain, local asset,
vault, controls and caller. The native SCCP route escrow and authentication
of remote messages remain outside this model.
-/
namespace SoraSwap.BridgeCustody
open Settlement
variable {n : Nat}

structure Listing (n : Nat) where
  asset : Ledger.Asset
  registrant : Fin n
  home : Int
  decimals : Int
  fee : Nat

structure Book (n : Nat) where
  ledger : Ledger.State n
  entries : Key → Option (Listing n)

namespace Projection

def register (auth : Ledger.Admit n) (s : Book n) (enabled : Bool)
    (treasury caller : Fin n) (coin : Ledger.Asset) (fee : Nat)
    (key : Key) (asset : Ledger.Asset) (home decimals : Int) : Option (Book n) := do
  guard (enabled ∧ (s.entries key).isNone ∧ home ≥ 0 ∧ decimals ≥ 0 ∧ decimals ≤ 28)
  let out ← if caller ≠ treasury ∧ fee > 0 then
      Ledger.step auth s.ledger ⟨coin, .transfer caller treasury fee⟩
    else some s.ledger
  return ⟨out, fun i => if i = key then some ⟨asset, caller, home, decimals, fee⟩ else s.entries i⟩

end Projection

open Projection

variable {auth : Ledger.Admit n} {a b : Book n} {treasury caller vault : Fin n}
  {coin asset : Ledger.Asset} {key : Key} {enabled : Bool} {fee : Nat} {home decimals : Int}

/-- The recorded fee is the configured fee. Listing by the treasury
    records the terms but does not pay an additional fee to itself. -/
theorem listed (ok : register auth a enabled treasury caller coin fee key asset home decimals = some b) :
    enabled ∧ a.entries key = none ∧ home ≥ 0 ∧ 0 ≤ decimals ∧ decimals ≤ 28 ∧
    b.entries key = some ⟨asset, caller, home, decimals, fee⟩ ∧
    (∀ i, i ≠ key → b.entries i = a.entries i) ∧
    (if caller ≠ treasury ∧ fee > 0 then
      Ledger.step auth a.ledger ⟨coin, .transfer caller treasury fee⟩ = some b.ledger
     else b.ledger = a.ledger) ∧
    (∀ op who coin' f, register auth b true treasury who coin' f key asset home decimals ≠ some op) := by
  have fail : (failure : Option Unit) = none := rfl
  by_cases accepted : enabled ∧ (a.entries key).isNone ∧ home ≥ 0 ∧ decimals ≥ 0 ∧ decimals ≤ 28
  · simp only [register, guard, ite_eq_left accepted, pure_bind] at ok
    obtain ⟨on, fresh, valid, lo, hi⟩ := accepted
    have empty := Option.isNone_iff_eq_none.mp fresh
    split at ok
    · rename_i pay
      obtain ⟨out, step, h⟩ := Option.bind_eq_some_iff.mp ok
      cases h
      refine ⟨on, empty, valid, lo, hi, by simp, fun i away => by simp [away], ?_, ?_⟩
      · rw [ite_eq_left pay]; exact step
      · intro op who coin' f
        simp [register, guard, fail]
    · rename_i free
      cases ok
      refine ⟨on, empty, valid, lo, hi, by simp, fun i away => by simp [away], ?_, ?_⟩
      · rw [ite_eq_right free]
      · intro op who coin' f
        simp [register, guard, fail]
  · simp only [register, guard, ite_eq_right accepted, fail] at ok
    contradiction

theorem fee_paid (ok : register auth a enabled treasury caller coin fee key asset home decimals = some b) :
    let paid := if caller = treasury then 0 else fee
    b.ledger.balance coin caller + paid = a.ledger.balance coin caller ∧
    b.ledger.balance coin treasury = a.ledger.balance coin treasury + paid ∧
    (∀ i, i ≠ caller → i ≠ treasury → b.ledger.balance coin i = a.ledger.balance coin i) ∧
    (∀ x, x ≠ coin → b.ledger.balance x = a.ledger.balance x) ∧ b.ledger.supply = a.ledger.supply := by
  obtain ⟨_,_,_,_,_,_,_,applied,_⟩ := listed ok
  split at applied
  · rename_i paying
    obtain ⟨_, balance, supply⟩ := Ledger.exact_step applied
    refine ⟨?_, ?_, ?_, fun x h => (Ledger.frame applied x h).2.2, ?_⟩
    · simpa [Ledger.debit, Ledger.credit, paying.1] using (balance caller).2
    · simpa [Ledger.debit, Ledger.credit, paying.1, Ne.symm paying.1] using (balance treasury).2
    · intro i x y
      simpa [Ledger.debit, Ledger.credit, x, y] using (balance i).2
    · funext x
      by_cases same : x = coin
      · simpa [Ledger.issued, Ledger.destroyed, same] using supply
      · exact (Ledger.frame applied x same).2.1
  · rename_i skip
    by_cases same : caller = treasury
    · simp [applied, same]
    · have zero : fee = 0 := by omega
      simp [applied, zero]

/-- Listing fees preserve another user's backing if the fee cannot
    debit the protected vault for this asset. -/
theorem listing_backed (ok : register auth a enabled treasury caller coin fee key asset home decimals = some b)
    (backed : Ledger.Backed a.ledger) (tracked : Ledger.Asset) (away : tracked = coin → caller ≠ vault) :
    Ledger.Backed b.ledger ∧ a.ledger.balance tracked vault ≤ b.ledger.balance tracked vault := by
  obtain ⟨_, _, _, _, _, _, _, applied, _⟩ := listed ok
  split at applied
  · refine ⟨Ledger.preserves applied backed, ?_⟩
    by_cases same : tracked = coin
    · subst tracked
      have h := ((Ledger.exact_step applied).2.1 vault).2
      simp [Ledger.debit, Ne.symm (away rfl)] at h
      omega
    · rw [(Ledger.frame applied tracked same).2.2]; exact Nat.le_refl _
  · rw [applied]; exact ⟨backed, Nat.le_refl _⟩

/-- Sum distinct local keys using the same underlying balance. -/
def allocated (keys : List Key) (s : State n) := (keys.map s.locked).sum

structure Group (c : Registry n) (coin : Ledger.Asset) (vault : Fin n) (keys : List Key) : Prop where
  unique : keys.Nodup
  localKeys : ∀ k ∈ keys, c.homeDomain k = 0 ∧ c.asset k = coin ∧ c.vault k = vault

/-- Cover all local keys in use at this balance. A foreign burn or
    deposit into a different vault must not spend this vault's balance. -/
def Protected (c : Registry n) (coin : Ledger.Asset) (vault : Fin n)
    (keys : List Key) (e : Call n) : Prop :=
  let k := c.key e.route
  c.asset k = coin →
    (c.homeDomain k = 0 → c.vault k = vault → k ∈ keys) ∧
    ∀ x dst, e.direction = .send x dst → x ≠ vault

variable {c : Registry n} {p : Controls n} {s t : State n} {e : Call n} {keys : List Key}

private theorem lock_sum (ok : settle c p auth s e = some t) (group : Group c coin vault keys) :
    allocated keys t + (if c.key e.route ∈ keys ∧ e.outgoing = false then e.amount else 0) =
    allocated keys s + (if c.key e.route ∈ keys ∧ e.outgoing = true then e.amount else 0) := by
  induction keys with
  | nil => simp [allocated]
  | cons k tail ih =>
    obtain ⟨unseen, unique⟩ := List.nodup_cons.mp group.unique
    have home := (group.localKeys k (by simp)).1
    have smaller := ih ⟨unique, fun j hj => group.localKeys j (List.mem_cons_of_mem _ hj)⟩
    have head := locked_delta ok k
    simp only [localFlow, home, true_and] at head
    simp only [allocated, List.map_cons, List.sum_cons, List.mem_cons] at smaller ⊢
    by_cases current : c.key e.route = k
    · simp [current, unseen] at head smaller ⊢
      omega
    · simp [current, Ne.symm current] at head smaller ⊢
      omega

private theorem no_debit {action : Ledger.Action n}
    (step : Ledger.step auth s.ledger ⟨coin, action⟩ = some t.ledger)
    (zero : Ledger.debit vault action = 0) :
    s.ledger.balance coin vault ≤ t.ledger.balance coin vault := by
  have delta := ((Ledger.exact_step step).2.1 vault).2
  simp only [zero, Nat.add_zero] at delta
  omega

private theorem outside (ok : settle c p auth s e = some t)
    (protectedBalance : Protected c coin vault keys e)
    (absent : c.key e.route ∉ keys) :
    s.ledger.balance coin vault ≤ t.ledger.balance coin vault := by
  by_cases same : c.asset (c.key e.route) = coin
  · obtain ⟨complete, away⟩ := protectedBalance same
    rw [← same]
    have moved := ledger_effect ok
    cases dir : e.direction with
    | send sender dst =>
      have other := Ne.symm (away sender dst dir)
      by_cases home : c.homeDomain (c.key e.route) = 0 <;>
        simp [operation, dir, home, effect] at moved <;>
        exact no_debit (s := s) (t := t) moved (by simp [Ledger.debit, other])
    | receive who recipient =>
      by_cases home : c.homeDomain (c.key e.route) = 0
      · have other : vault ≠ c.vault (c.key e.route) :=
          fun eq => absent (complete home eq.symm)
        by_cases self : recipient = c.vault (c.key e.route)
        · simp [operation, dir, home, self, effect] at moved
          rw [moved]; exact Nat.le_refl _
        · simp [operation, dir, home, self, effect] at moved
          exact no_debit (s := s) (t := t) moved (by simp [Ledger.debit, other])
      · simp [operation, dir, home, effect] at moved
        exact no_debit (s := s) (t := t) moved rfl
  · rw [(other_asset ok (Ne.symm same)).2]; exact Nat.le_refl _

private theorem surplus_step (ok : settle c p auth s e = some t) (group : Group c coin vault keys)
    (protect : Protected c coin vault keys e) :
    allocated keys t + s.ledger.balance coin vault ≤
      t.ledger.balance coin vault + allocated keys s := by
  have delta := lock_sum ok group
  by_cases member : c.key e.route ∈ keys
  · obtain ⟨home, eq, store⟩ := group.localKeys _ member
    rw [← eq, ← store]
    cases dir : e.direction with
    | send sender dst =>
      have moved := (outbound_exact ok dir).2
      simp [home] at moved
      simp [member, Call.outgoing, dir] at delta
      omega
    | receive who recipient =>
      have moved := inbound_exact ok dir
      simp [home] at moved
      simp [member, Call.outgoing, dir] at delta
      split at moved
      · rw [moved]; omega
      · omega
  · simp [member] at delta
    have := outside ok protect member
    omega

/-- All initial surplus stays outside the sum owed to local keys. This
    includes the case where a release to the vault only retires a lock. -/
theorem surplus {calls : List (Call n)} (run : Run c s calls t)
    (group : Group c coin vault keys) (protect : ∀ e ∈ calls, Protected c coin vault keys e) :
    allocated keys t + s.ledger.balance coin vault ≤
      t.ledger.balance coin vault + allocated keys s := by
  induction run with
  | nil => omega
  | cons head _ ih =>
    have one := surplus_step head group (protect _ (.head _))
    have later := ih (fun e mem => protect e (.tail _ mem))
    omega

/-- Several distinct local keys may share a vault and asset. Count each
    key just once, even when multiple routes use it. -/
theorem backing {calls : List (Call n)} (run : Run c s calls t)
    (group : Group c coin vault keys) (protect : ∀ e ∈ calls, Protected c coin vault keys e)
    (enough : allocated keys s ≤ s.ledger.balance coin vault) :
    allocated keys t ≤ t.ledger.balance coin vault := by
  have := surplus run group protect
  omega

private theorem untouched {u v : Ledger.State n} {op : Ledger.Op n}
    (ok : Ledger.step auth u op = some v) (absent : v.policy coin = .absent) :
    u.policy coin = .absent ∧ coin ≠ op.asset := by
  by_cases same : coin = op.asset
  · subst coin
    unfold Ledger.step at ok
    split at ok
    · rename_i accepted
      cases ok
      change (if op.asset = op.asset then Ledger.nextPolicy (u.policy op.asset) op.action
        else u.policy op.asset) = .absent at absent
      cases a : op.action <;> cases b : u.policy op.asset <;>
        simp [a,b,Ledger.nextPolicy,Ledger.allowed] at accepted absent
    · contradiction
  · exact ⟨(Ledger.frame ok coin same).1.symm.trans absent,same⟩

/-- A positive local obligation implies the underlying asset is installed.
    This follows from the first real lock and persistence of registration. -/
theorem active {calls : List (Call n)} (run : Run c s calls t)
    (group : Group c coin vault keys) (absent : t.ledger.policy coin = .absent) :
    allocated keys t ≤ allocated keys s ∧ s.ledger.policy coin = .absent := by
  induction run with
  | nil => exact ⟨Nat.le_refl _,absent⟩
  | @cons a b _ call _ _ _ head _ ih =>
    obtain ⟨later,missing⟩ := ih absent
    have effectOk := ledger_effect head
    have delta := lock_sum head group
    have prior : a.ledger.policy coin = .absent := by
      cases op : operation c call with
      | none =>
        simp [op,effect] at effectOk
        rwa [effectOk]
      | some instr =>
        rw [op] at effectOk
        exact (untouched (op := instr) effectOk missing).1
    refine ⟨Nat.le_trans later ?_,prior⟩
    by_cases member : c.key call.route ∈ keys
    · obtain ⟨home,asset,_⟩ := group.localKeys _ member
      cases dir : call.direction with
      | send src dst =>
        simp [operation,dir,home,effect] at effectOk
        exact False.elim ((untouched effectOk missing).2 asset.symm)
      | receive => simp [member,Call.outgoing,dir] at delta; omega
    · simp [member] at delta
      omega

private theorem share {key : Key} (member : key ∈ keys) (t : State n) :
    t.locked key ≤ allocated keys t := by
  induction keys with
  | nil => cases member
  | cons i rest ih =>
    simp only [allocated,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

private theorem zero (l : Ledger.State n) (keys : List Key) :
    allocated keys (initial l) = 0 := by
  induction keys <;> simp_all [allocated,initial]

/-- For a local inbound call after a protected history starting with no
    locks, the bridge gates and host approval suffice. No extra assumptions
    about ledger funding, registration or unrelated routes are needed.
    A vault-addressed retirement performs no transfer and needs no grant. -/
theorem release_iff {l : Ledger.State n} {calls : List (Call n)} {who recipient : Fin n}
    (run : Run c (initial l) calls t)
    (group : Group c coin vault keys) (protect : ∀ x ∈ calls, Protected c coin vault keys x)
    (member : c.key e.route ∈ keys) (dir : e.direction = .receive who recipient) :
    (∃ z, settle c p auth t e = some z) ↔
      permitted c p t e ∧ (recipient ≠ vault →
        auth t.ledger ⟨coin,.transfer vault recipient e.amount⟩ = true) := by
  obtain ⟨home,asset,store⟩ := group.localKeys _ member
  constructor
  · rintro ⟨z,ok⟩
    have moved := ledger_effect ok
    refine ⟨?_,?_⟩
    · unfold settle at ok
      split at ok
      · assumption
      · contradiction
    · intro away
      simp [operation,dir,home,asset,store,away,effect] at moved
      exact (Ledger.exact_step moved).1
  · rintro ⟨guard,grant⟩
    rw [settle,ite_eq_left guard]
    by_cases self : recipient = vault
    · simp [operation,dir,home,store,self,effect]
    have enabled := guard
    simp [permitted,dir,home] at enabled
    have pos : 0 < e.amount := enabled.1.2
    have bounded : e.amount ≤ t.locked (c.key e.route) := enabled.2.2
    have book := Nat.le_trans bounded (share member t)
    have funded := Nat.le_trans book (backing run group protect (by rw [zero]; omega))
    have installed : t.ledger.policy coin ≠ .absent := by
      intro missing
      have small := (active run group missing).1
      rw [zero] at small
      omega
    simp [operation,dir,home,store,asset,self,effect,Ledger.step,grant self,
      Ledger.allowed,installed,pos,funded]

end SoraSwap.BridgeCustody

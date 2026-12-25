/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeBatch

/-!
A successful SCCP release records the requested credits. The governance
kernel also chooses the actual balance partitions and any maintenance
charges. For a direct release, recheck those plans in order using the
intermediate ledger and policy, including any initial registration.
Every key uses the asset of the mandated network, whichever it is.
-/
namespace SoraSwap.NativeBridgeCredits
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Evidence Mandate Observation)
open BridgeClaims (units net feeUnits)
set_option Elab.async false

variable {P : Type} {n : Nat}

def key (e : Env P) (network : Nat) (a : AccountId) : AssetKey := ⟨a,e.asset network,.global⟩

def debit (e : Env P) (m : Mandate n) (k : AssetKey) :=
  if k = key e m.network m.escrow then units m.permit.payout else 0

def credit (e : Env P) (m : Mandate n) (k : AssetKey) :=
  (if k = key e m.network m.beneficiary then net m.permit.payout else 0) +
  (if m.sink.map (key e m.network) = some k then feeUnits m.permit.payout else 0)

def legs (m : Mandate n) :=
  let x := m.permit.payout
  let fee := min x.fee x.gross
  credits m.beneficiary (x.gross - fee) m.sink fee

def start (m : Mandate n) (o : Observation P n) (registered : Bool) :=
  let x := m.permit.payout
  let created := if 0 < x.gross - min x.fee x.gross ∧ registered = false then some m.beneficiary else none
  withAccounts o.prior.ledger (newAccount (.release created x.gross (legs m)))

def direct (e : Env P) (z : Authz) (network : Nat) (esc : AccountId) :
    List (AccountId × Nat) → P → Iroha.Ledger → Bool
  | [],_,_ => true
  | (a,q) :: cs,p,l =>
    match e.kernel.prepare p l z .sccpRelease esc (key e network esc) (key e network a)
        (q * Sccp.unit) with
    | none => false
    | some plan =>
      decide (plan.src = key e network esc ∧ plan.dst = key e network a) && plan.charges.isEmpty &&
        match l.move plan.src plan.dst (q * Sccp.unit) with
        | .error _ => false
        | .ok next => direct e z network esc cs plan.next next

def check (e : Env P) (m : Mandate n) (o : Observation P n) :=
  match e.classify o.prior.fam.pol o.prior.ledger m.permit.payout.recipient with
  | some (.creditable a registered) =>
    decide (a = m.beneficiary) &&
      direct e o.prior.authz m.network m.escrow (legs m) o.prior.fam.pol (start m o registered)
  | _ => false

def received (e : Env P) (network : Nat) (k : AssetKey) (cs : List (AccountId × Nat)) :=
  (cs.map fun x => if k = key e network x.1 then x.2 * Sccp.unit else 0).sum

variable {e : Env P} {z : Authz} {network : Nat} {esc : AccountId} {cs : List (AccountId × Nat)}
  {p p' : P} {l l' : Iroha.Ledger} {c : Settlement.Registry n} {xor : SoraSwap.Ledger.Asset}
  {v : World (State P)} {m : Mandate n} {o : Observation P n}

theorem movement {src dst : AssetKey} {q : Nat} (h : l.move src dst q = .ok l') (k : AssetKey) :
    l'.amount k + (if k = src then q else 0) = l.amount k + (if k = dst then q else 0) := by
  obtain ⟨_,enough,_,_,_,_,_,_,amount⟩ := Iroha.Ledger.move_ok h
  rw [amount]
  by_cases same : src = dst
  · simp [same]
  by_cases fromKey : k = src
  · subst k
    simp [same,Nat.sub_add_cancel enough]
  by_cases toKey : k = dst
  · subst k
    simp [same,fromKey]
  simp [same,fromKey,toKey]

theorem paidAll (h : PaidAll e z network esc cs p l p' l')
    (ok : direct e z network esc cs p l = true) :
    l'.spec = l.spec ∧ ∀ k, l'.amount k + (if k = key e network esc then (cs.map fun x => x.2 * Sccp.unit).sum else 0) =
      l.amount k + received e network k cs := by
  induction cs generalizing p l with
  | nil =>
    obtain ⟨_,rfl⟩ := h
    simp [received]
  | cons x cs ih =>
    obtain ⟨a,q⟩ := x
    obtain ⟨next,after,⟨_,plan,aux,prepare,charges,moved,rfl⟩,tail⟩ := h
    change e.kernel.prepare p l z .sccpRelease esc (key e network esc) (key e network a)
        (q * Sccp.unit) =
      some plan at prepare
    rw [direct,prepare] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at ok
    obtain ⟨⟨⟨src,dst⟩,free⟩,steps⟩ := ok
    simp only [free,chargeEvents,List.map_nil,replay,Except.ok.injEq] at charges
    subst aux
    rw [moved] at steps
    obtain ⟨specification,all⟩ := ih tail steps
    obtain ⟨_,_,_,_,_,_,specEq,_⟩ := Iroha.Ledger.move_ok moved
    refine ⟨specification.trans specEq,?_⟩
    intro k
    have rest := all k
    have one := movement moved k
    rw [src,dst] at one
    simp only [received,List.map_cons,List.sum_cons] at rest ⊢
    by_cases same : k = key e network esc <;> simp only [same,if_true,if_false] at one rest ⊢ <;> omega

theorem credit_eq (e : Env P) (m : Mandate n) (k : AssetKey) :
    received e m.network k (legs m) = credit e m k := by
  unfold received credit legs net feeUnits
  simp only [BridgeClaims.unit,Sccp.unit,credits]
  cases sink : m.sink with
  | none =>
    simp only [Option.map_none,reduceCtorEq,if_false,Nat.add_zero]
    split
    · simp
    · rename_i h
      simp [Nat.eq_zero_of_not_pos h]
  | some b =>
    by_cases alias : b = m.beneficiary
    · subst b
      simp [Nat.add_mul,eq_comm]
      split <;> simp_all
    simp only [Option.some.injEq,alias,if_false,List.map_append,List.sum_append,Option.map_some]
    congr 1
    · split
      · simp
      · rename_i h
        simp [Nat.eq_zero_of_not_pos h]
    · split
      · simp [eq_comm]
      · rename_i h
        simp [Nat.eq_zero_of_not_pos h]

theorem registered (l : Iroha.Ledger) (accounts : List AccountId) (k : AssetKey) :
    (withAccounts l accounts).amount k = l.amount k := by
  induction accounts generalizing l with
  | nil => rfl
  | cons a as ih => rw [withAccounts,ih]; rfl

theorem registerSpec (l : Iroha.Ledger) (accounts : List AccountId) :
    (withAccounts l accounts).spec = l.spec := by
  induction accounts generalizing l with
  | nil => rfl
  | cons a as ih => rw [withAccounts,ih]

theorem effect (h : Evidence e c xor v m o) (ok : check e m o = true) :
    o.later.ledger.spec = o.prior.ledger.spec ∧
    ∀ k, o.later.ledger.amount k + debit e m k = o.prior.ledger.amount k + credit e m k := by
  obtain ⟨reg,classified,_,_,total,paid⟩ := h.credited
  unfold check at ok
  rw [classified] at ok
  have pass : direct e o.prior.authz m.network m.escrow (legs m) o.prior.fam.pol (start m o reg) = true :=
    (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨same,all⟩ := paidAll paid pass
  refine ⟨same.trans (registerSpec _ _),?_⟩
  intro k
  have step := all k
  change ((legs m).map fun x => x.2 * Sccp.unit).sum = units m.permit.payout at total
  change o.later.ledger.amount k +
      (if k = key e m.network m.escrow then ((legs m).map fun x => x.2 * Sccp.unit).sum else 0) =
    (start m o reg).amount k + received e m.network k (legs m) at step
  unfold start at step
  rw [total,credit_eq,registered] at step
  exact step

theorem spec (h : Evidence e c xor v m o) (ok : check e m o = true) :
    o.later.ledger.spec = o.prior.ledger.spec :=
  (effect h ok).1

theorem wallet (h : Evidence e c xor v m o) (ok : check e m o = true) (k : AssetKey) :
    o.later.ledger.amount k + debit e m k = o.prior.ledger.amount k + credit e m k :=
  (effect h ok).2 k

theorem unchanged (h : Evidence e c xor v m o) (ok : check e m o = true) {k : AssetKey}
    (source : k ≠ key e m.network m.escrow) (target : k ≠ key e m.network m.beneficiary)
    (sink : m.sink.map (key e m.network) ≠ some k) :
    o.later.ledger.amount k = o.prior.ledger.amount k := by
  simpa only [debit,credit,source,target,sink,if_false,Nat.add_zero] using wallet h ok k

theorem escrow (h : Evidence e c xor v m o) (ok : check e m o = true) :
    credit e m (key e m.network m.escrow) = 0 := by
  have all := wallet h ok (key e m.network m.escrow)
  rw [debit,if_pos rfl] at all
  have exactDebit : o.later.ledger.amount (key e m.network m.escrow) + units m.permit.payout =
      o.prior.ledger.amount (key e m.network m.escrow) := h.escrow
  rw [exactDebit] at all
  exact Nat.add_left_cancel (all.symm.trans (Nat.add_zero _).symm)

theorem positive (h : Evidence e c xor v m o) (ok : check e m o = true)
    {k : AssetKey} (pos : 0 < credit e m k) :
    k ≠ key e m.network m.escrow ∧ o.later.ledger.amount k = o.prior.ledger.amount k + credit e m k := by
  have other : k ≠ key e m.network m.escrow := by
    rintro rfl
    rw [escrow h ok] at pos
    exact (Nat.lt_irrefl _ pos)
  exact ⟨other,by simpa [debit,other] using wallet h ok k⟩

theorem beneficiary (e : Env P) (m : Mandate n) :
    credit e m (key e m.network m.beneficiary) =
      if m.sink = some m.beneficiary then units m.permit.payout else net m.permit.payout := by
  cases sink : m.sink with
  | none => simp [credit,sink]
  | some a =>
    by_cases alias : a = m.beneficiary
    · simp [credit,sink,alias,BridgeClaims.split]
    · simp [credit,sink,key,alias]

theorem fees {a : AccountId} (sink : m.sink = some a) (separate : a ≠ m.beneficiary) :
    credit e m (key e m.network a) = feeUnits m.permit.payout := by
  simp [credit,sink,key,separate]

/-- Include each potential recipient exactly once, even when the same
    account receives both the user's payout and the fee. -/
def destinations (e : Env P) (m : Mandate n) :=
  key e m.network m.beneficiary ::
    match m.sink with
    | none => []
    | some a => if a = m.beneficiary then [] else [key e m.network a]

theorem total (h : Evidence e c xor v m o) :
    (destinations e m).Nodup ∧ ((destinations e m).map (credit e m)).sum = units m.permit.payout := by
  obtain ⟨_,_,_,available,_⟩ := h.credited
  unfold destinations
  cases sink : m.sink with
  | none =>
    have zero : min m.permit.payout.fee m.permit.payout.gross = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact available nonzero sink
    constructor
    · exact List.pairwise_singleton _ _
    · change credit e m (key e m.network m.beneficiary) + 0 = _
      rw [beneficiary,if_neg (by rw [sink]; exact nofun)]
      have full := BridgeClaims.split m.permit.payout
      rw [feeUnits,zero,Nat.zero_mul] at full
      exact full
  | some a =>
    dsimp only
    by_cases alias : a = m.beneficiary
    · subst a
      rw [if_pos rfl]
      constructor
      · exact List.pairwise_singleton _ _
      · change credit e m (key e m.network m.beneficiary) + 0 = _
        rw [beneficiary,if_pos sink,Nat.add_zero]
    · rw [if_neg alias]
      have distinct : key e m.network m.beneficiary ≠ key e m.network a := by simp [key,Ne.symm alias]
      constructor
      · exact List.nodup_cons.mpr ⟨fun x => distinct (List.mem_singleton.mp x),List.pairwise_singleton _ _⟩
      · change credit e m (key e m.network m.beneficiary) + (credit e m (key e m.network a) + 0) = _
        have apart : m.sink ≠ some m.beneficiary :=
          fun eq => alias (Option.some.inj (sink.symm.trans eq))
        rw [beneficiary,if_neg apart,fees sink alias,Nat.add_zero,BridgeClaims.split]

end SoraSwap.NativeBridgeCredits

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeCredits.movement,
      `SoraSwap.NativeBridgeCredits.paidAll,
      `SoraSwap.NativeBridgeCredits.credit_eq,
      `SoraSwap.NativeBridgeCredits.registered,
      `SoraSwap.NativeBridgeCredits.registerSpec,
      `SoraSwap.NativeBridgeCredits.effect,
      `SoraSwap.NativeBridgeCredits.spec,
      `SoraSwap.NativeBridgeCredits.wallet,
      `SoraSwap.NativeBridgeCredits.unchanged,
      `SoraSwap.NativeBridgeCredits.escrow,
      `SoraSwap.NativeBridgeCredits.positive,
      `SoraSwap.NativeBridgeCredits.beneficiary,
      `SoraSwap.NativeBridgeCredits.fees,
      `SoraSwap.NativeBridgeCredits.total] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

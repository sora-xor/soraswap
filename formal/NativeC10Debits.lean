/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Charges

/-!
Identify every positive debit from an individual key in trace order.
For a protected key even a fully refunded fee counts as a debit.
-/
namespace SoraSwap.NativeC10Debits
open Iroha (AccountId AssetKey LedgerEvent replay)
open Native (total debit)
open NativeWallet (paid volume)
open NativePosting (Tagged full selected auxiliary)
open NativeC10Settlement (Settlement tagged)
open NativeC10Charges (within)
open NativeScale (Layout)
open NativeProgram (Store)
open NativeDirect (Row segments direct)
open NativeEffects (trace)

def outgoing (k : AssetKey) : Iroha.Ledger → List LedgerEvent → List LedgerEvent
  | _,[] => []
  | l,e :: es =>
    match e.apply l with
    | .error _ => []
    | .ok u =>
      let rest := outgoing k u es
      if 0 < debit l k e then e :: rest else rest

def allowance (protect : AccountId → Bool) (limit : AssetKey → Nat) (k : AssetKey) :=
  if protect k.account then 0 else limit k

variable {l u : Iroha.Ledger} {xs : List Tagged} {k : AssetKey}

theorem ordered (ok : replay (full xs) l = .ok u)
    (kind : ∀ e ∈ selected xs, NativeWallet.principal e)
    (zero : auxiliary debit k l xs = 0) :
    outgoing k l (full xs) = (selected xs).filter (fun e => decide (0 < paid k e)) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨m,step,rest⟩ := Iroha.replay_cons_ok ok
    change outgoing k l (e :: full xs) = _
    cases b
    · change ∀ a ∈ selected xs, _ at kind
      simp only [auxiliary,step,Bool.false_eq_true,↓reduceIte,Nat.add_eq_zero_iff] at zero
      rw [outgoing,step]
      simp only [zero.1,Nat.lt_irrefl,↓reduceIte]
      exact ih rest kind zero.2
    · change ∀ a ∈ e :: selected xs, _ at kind
      have eq := NativePosting.charge l k e (kind e (by simp))
      simp only [auxiliary,step,↓reduceIte,Nat.zero_add] at zero
      change _ = (e :: selected xs).filter _
      rw [outgoing,step,List.filter_cons]
      simp only [eq,ih rest (fun x mem => kind x (by simp [mem])) zero,decide_eq_true_eq]

theorem noLoss {log : List LedgerEvent} (ok : replay log l = .ok u)
    (keep : ∀ e ∈ log, e.retires k.definition = false)
    (none : outgoing k l log = []) {pre post} (cut : log = pre ++ post) :
    ∃ mid, replay pre l = .ok mid ∧ l.amount k ≤ mid.amount k ∧ total debit k l pre = 0 := by
  subst log
  induction pre generalizing l with
  | nil => exact ⟨l,rfl,Nat.le_refl _,rfl⟩
  | cons e pre ih =>
    obtain ⟨m,step,rest⟩ := Iroha.replay_cons_ok ok
    simp only [List.cons_append,outgoing,step] at none
    split at none
    · contradiction
    rename_i zero
    have no := Nat.eq_zero_of_not_pos zero
    obtain ⟨v,hit,le,free⟩ := ih rest (fun a mem => keep a (List.mem_cons_of_mem _ mem)) none
    have balance := (Native.exact_event k step (keep e (by simp))).2
    exact ⟨v,by simp [replay,step,hit],by omega,by simp [total,step,no,free]⟩

variable {n : Nat} {m : Layout n} {w v : Store} {t : Ledger.State n}
  {os : List (Ledger.Op n)} {rs : List Row} {log : List LedgerEvent}
  {protect : AccountId → Bool} {limit : AssetKey → Nat}

theorem exactDebits (h : Settlement m w v t os rs) (posted : log = trace (segments rs))
    (pass : within w.numeric.ledger (os.map m.event) log (allowance protect limit) = true)
    (guarded : protect k.account = true) :
    outgoing k w.numeric.ledger log = (os.map m.event).filter (fun e => decide (0 < paid k e)) ∧
    total debit k w.numeric.ledger log = volume (paid k) (os.map m.event) := by
  have bound := (NativeC10Charges.checked h posted).mp pass k
  simp only [allowance,guarded,↓reduceIte] at bound
  have zero := Nat.eq_zero_of_le_zero bound
  have seq := ordered h.ledger.replayed h.ledger.kind zero
  rw [h.ordered,tagged,NativePosting.full_mark,← posted] at seq
  exact ⟨seq,by rw [NativeC10Charges.gross h posted,zero,Nat.add_zero]⟩

theorem absent (h : Settlement m w v t os rs) (posted : log = trace (segments rs))
    (pass : within w.numeric.ledger (os.map m.event) log (allowance protect limit) = true)
    (owners : direct protect rs = true)
    (guarded : protect k.account = true) (missing : k.account ∉ rs.map Row.actor)
    {pre post} (cut : log = pre ++ post) :
    ∃ mid, replay pre w.numeric.ledger = .ok mid ∧ w.numeric.ledger.amount k ≤ mid.amount k ∧
      total debit k w.numeric.ledger pre = 0 := by
  have none := (exactDebits h posted pass guarded).1
  rw [← h.ordered,tagged,NativePosting.selected_mark,NativeEffects.principal,segments,
    List.map_map] at none
  have eq : full (tagged rs) = log := by rw [posted,tagged,NativePosting.full_mark]
  have ok := h.ledger.replayed
  have keep := h.ledger.keeps k.definition
  rw [eq] at ok keep
  apply noLoss ok keep _ cut
  rw [none,List.filter_eq_nil_iff]
  intro e mem
  obtain ⟨row,inside,rfl⟩ := List.mem_map.mp mem
  intro pos
  have actor := NativeDirect.direct_iff.mp owners row inside k (of_decide_eq_true pos) guarded
  exact missing (List.mem_map.mpr ⟨row,inside,actor⟩)

end SoraSwap.NativeC10Debits

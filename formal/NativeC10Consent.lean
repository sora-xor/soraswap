/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10DebitPosition

/-!
A contract acts as its protocol subject. Check the payer independently
against the browser caller. Preserve direct-owner enforcement for the
other protected accounts and allow no auxiliary debit at any guarded key.
-/
namespace SoraSwap.NativeC10Consent
open Iroha (AccountId AssetKey LedgerEvent replay)
open NativeOwnerRules (controls)
open NativeC10Debits (allowance outgoing)
open NativeC10Settlement (Settlement tagged)
open NativeC10Protection (Protected)
open NativeProgram (Store)
open NativeScale (Layout)
open NativePosting (auxiliary)
open NativeDirect (Row segments)
open NativeEffects (trace)
open NativeWallet (paid volume)
open Native (total debit)

abbrev Users := AccountId → Bool
abbrev Limits := AssetKey → Nat

def guarded (users : Users) (caller : AccountId) (id : AccountId) :=
  decide (id = caller) || users id

def others (users : Users) (caller : AccountId) (id : AccountId) :=
  decide (id ≠ caller) && users id

def cap (users : Users) (limit : Limits) (caller : AccountId) :=
  allowance (guarded users caller) limit

variable {n : Nat}

/-- The registered check below authenticates the caller and the journal. -/
def payers (m : Layout n) (users : Users) (caller : AccountId) (os : List (Ledger.Op n)) :=
  os.all fun op => controls (guarded users caller) caller (m.event op)

variable {m : Layout n} {users : Users} {limit : Limits} {caller : AccountId}
  {os : List (Ledger.Op n)} {w z : Store} {rs : List Row} {log : List LedgerEvent}
  {last : Ledger.State n} {k : AssetKey} {pre post : List LedgerEvent}

theorem self (users : Users) (caller : AccountId) : guarded users caller caller = true := by
  simp [guarded]

theorem checked : payers m users caller os = true ↔
    ∀ o ∈ os, ∀ key, 0 < paid key (m.event o) → guarded users caller key.account = true →
      key.account = caller := by
  simp only [payers,List.all_eq_true,NativeOwnerRules.controls_iff]

theorem refused : payers m users caller os = false ↔
    ∃ before o after k, os = before ++ o :: after ∧ payers m users caller before = true ∧
      0 < paid k (m.event o) ∧ users k.account = true ∧ k.account ≠ caller := by
  constructor
  · induction os with
    | nil => simp [payers]
    | cons o os ih =>
      intro bad
      by_cases pass : controls (guarded users caller) caller (m.event o) = true
      · have failed : payers m users caller os = false := by
          simpa [payers,pass] using bad
        obtain ⟨before,x,after,key,cut,prior,rest⟩ := ih failed
        refine ⟨o::before,x,after,key,by rw [cut]; rfl,?_,rest⟩
        simpa [payers,pass] using prior
      · have h := mt (NativeOwnerRules.controls_iff _ _).mpr pass
        apply Classical.byContradiction
        intro no
        apply h
        intro key pos guard
        by_cases eq : key.account = caller
        · exact eq
        · exact False.elim (no ⟨[],o,os,key,rfl,rfl,pos,by simpa [guarded,eq] using guard,eq⟩)
  · rintro ⟨before,o,after,key,rfl,_,positive,known,other⟩
    apply Bool.eq_false_iff.mpr
    intro pass
    exact other (checked.mp pass o (by simp) key positive (by simp [guarded,known]))

structure Safe (m : Layout n) (users : Users) (caller : AccountId)
    (w z : Store) (os : List (Ledger.Op n)) (rs : List Row) (log : List LedgerEvent) : Prop where
  payer : ∀ o ∈ os, ∀ key, 0 < paid key (m.event o) → guarded users caller key.account = true →
    key.account = caller
  zero : ∀ k : AssetKey, guarded users caller k.account = true →
    auxiliary debit k w.numeric.ledger (tagged rs) = 0
  ordered : ∀ k : AssetKey, guarded users caller k.account = true →
    outgoing k w.numeric.ledger log = (os.map m.event).filter (fun e => decide (0 < paid k e)) ∧
    total debit k w.numeric.ledger log = volume (paid k) (os.map m.event)
  other : ∀ k : AssetKey, users k.account = true → k.account ≠ caller →
    ∀ before after, log = before ++ after →
      ∃ u, replay before w.numeric.ledger = .ok u ∧ w.numeric.ledger.amount k ≤ u.amount k ∧
        total debit k w.numeric.ledger before = 0

theorem safe (settled : Settlement m w z last os rs) (posted : log = trace (segments rs))
    (base : Protected m (others users caller) (cap users limit caller) w z os rs log)
    (payersOK : payers m users caller os = true) :
    Safe m users caller w z os rs log := by
  have agree (key : AssetKey) :
      allowance (others users caller) (cap users limit caller) key = cap users limit caller key := by
    by_cases same : key.account = caller
    · simp [others,allowance,same]
    · cases known : users key.account <;> simp [allowance,others,cap,guarded,same,known]
  have bounded := (NativeC10Charges.checked settled posted).mpr
    (show ∀ key, auxiliary debit key w.numeric.ledger (tagged rs) ≤ cap users limit caller key from
      fun key => by rw [← agree]; exact base.charges key)
  have ordered := fun key hk => NativeC10Debits.exactDebits (k := key) settled posted
    (protect := guarded users caller) (limit := limit) bounded hk
  have payer := checked.mp payersOK
  refine ⟨payer,?_,ordered,?_⟩
  · intro key guard
    have cost := base.charges key
    rw [agree] at cost
    simpa only [cap,allowance,guard,↓reduceIte,Nat.le_zero] using cost
  · intro key known different before after cut
    have guard : guarded users caller key.account = true := by simp [guarded,known]
    have keep := settled.ledger.keeps key.definition
    rw [tagged,NativePosting.full_mark,← posted] at keep
    apply NativeC10Debits.noLoss base.complete keep _ cut
    rw [(ordered key guard).1,List.filter_eq_nil_iff]
    intro event mem positive
    obtain ⟨op,inside,rfl⟩ := List.mem_map.mp mem
    exact different (payer op inside key (of_decide_eq_true positive) guard)

/-- A trace prefix may end in the middle of a native handler. The
current debit total has already been paid for by a journal prefix. -/
theorem Safe.bound (h : Safe m users caller w z os rs log)
    (settled : Settlement m w z last os rs) (posted : log = trace (segments rs))
    (guard : guarded users caller k.account = true) (cut : log = pre ++ post) :
    ∃ u first rest, replay pre w.numeric.ledger = .ok u ∧ os = first ++ rest ∧
      total debit k w.numeric.ledger pre = volume (paid k) (first.map m.event) ∧
      total debit k w.numeric.ledger pre ≤ volume (paid k) (os.map m.event) ∧
      w.numeric.ledger.amount k ≤ u.amount k + volume (paid k) (first.map m.event) := by
  have events : NativePosting.full (tagged rs) = pre ++ post := by
    rw [tagged,NativePosting.full_mark,← posted,cut]
  obtain ⟨left,right,path,prior,_⟩ := List.map_eq_append_iff.mp events
  change NativePosting.full left = pre at prior
  obtain ⟨u,head,_,aux⟩ := NativePosting.cut settled.ledger path
  have sum := aux debit k
  have no := h.zero k guard
  have free : auxiliary debit k w.numeric.ledger left = 0 := by omega
  have eq := settled.ordered.symm
  rw [path,NativePosting.selected_append] at eq
  obtain ⟨first,rest,items,selected,_⟩ := List.map_eq_append_iff.mp eq
  have cost := head.debits k
  have balance := head.balances k
  rw [prior,← selected,free,Nat.add_zero] at cost
  rw [← selected,free] at balance
  refine ⟨u,first,rest,prior ▸ head.replayed,items,cost,?_,by omega⟩
  rw [cost,items,List.map_append,volume,volume,List.map_append,List.sum_append]
  exact Nat.le_add_right ..

end SoraSwap.NativeC10Consent

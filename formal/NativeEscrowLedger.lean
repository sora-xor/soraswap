/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEscrowChain
import NativePhysical
import NativeStored

/-! Rule out a temporary debit followed by replenishment. The principal
guards alone do not control extra events. Use the physical report that
locates every positive event at a principal execution. -/
namespace SoraSwap.NativeEscrowLedger
open Iroha (LedgerEvent AccountId AssetKey replay)
open NativeEscrowChain (routes Clear)
open NativePhysicalTrace (relevant)
open NativeEffects (trace)
open NativeDirect (segments)
open Native (total credit debit)
open NativeStored (flag cell)

def Safe (xs : List AccountId) (es : List LedgerEvent) :=
  ∀ e ∈ es.filter relevant, Clear xs e

variable {xs : List AccountId} {l u v : Iroha.Ledger} {k : AssetKey}
    {es pre post : List LedgerEvent} {e : LedgerEvent}

theorem physical {n : Nat} {p : SignerTimeline.Population}
    {entries users} {s : Ledger.State n} {steps : List (MultiSigner.Step p n)}
    {allow chain enc protect m w cs rs z}
    (h : NativePhysical.Report entries users s steps allow chain enc protect m w cs rs z) :
    Safe (routes w) (trace (segments rs)) := by
  intro event member
  obtain ⟨here,keep⟩ := List.mem_filter.mp member
  obtain ⟨left,right,split⟩ := List.append_of_mem here
  obtain ⟨_,_,_,_,_,_,_,_,_,_,before,step,_,_,eq,_⟩ := (h.each _ _ _ split keep).1
  rw [← eq,← (NativeEscrowChain.chain before).1]
  exact NativeEscrowChain.event step

theorem untouched (listed : k.account ∈ xs) (guard : relevant e = true → Clear xs e)
    (l : Iroha.Ledger) :
    e.retires k.definition = false ∧ debit l k e = 0 ∧ credit l k e = 0 := by
  cases e with
  | move s t q =>
    by_cases zero : q = 0
    · simp [LedgerEvent.retires,debit,credit,zero]
    have clear := guard (by simp [relevant,Nat.pos_of_ne_zero zero])
    have src : k ≠ s := fun eq => clear.1 (eq ▸ listed)
    have dst : k ≠ t := fun eq => clear.2 (eq ▸ listed)
    simp [LedgerEvent.retires,debit,credit,src,dst]
  | mint s q | burn s q =>
    by_cases zero : q = 0
    · simp [LedgerEvent.retires,debit,credit,zero]
    have clear := guard (by simp [relevant,Nat.pos_of_ne_zero zero])
    have diff : k ≠ s := fun eq => clear (eq ▸ listed)
    simp [LedgerEvent.retires,debit,credit,diff]
  | define | account => exact ⟨rfl,rfl,rfl⟩
  | retire | relocate => exact False.elim (guard rfl)

structure Fixed (k : AssetKey) (l : Iroha.Ledger) (es : List LedgerEvent) (u : Iroha.Ledger) : Prop where
  executed : replay es l = .ok u
  debits : total debit k l es = 0
  credits : total credit k l es = 0
  amount : u.amount k = l.amount k
  stored : u.bal k = cell (l.amount k) (es.foldl (flag k) (l.bal k).isSome)

theorem fixed (ok : replay es l = .ok u) (safe : Safe xs es) (listed : k.account ∈ xs) :
    Fixed k l es u := by
  have amounts : total debit k l es = 0 ∧ total credit k l es = 0 ∧ u.amount k = l.amount k := by
    induction es generalizing l with
    | nil => cases ok; exact ⟨rfl,rfl,rfl⟩
    | cons e es ih =>
      obtain ⟨mid,step,later⟩ := Iroha.replay_cons_ok ok
      obtain ⟨keep,paid,got⟩ := untouched (e := e) listed
        (fun h => safe e (List.mem_filter.mpr ⟨List.mem_cons_self,h⟩)) l
      have eq := (Native.exact_event k step keep).2
      rw [paid,got,Nat.add_zero,Nat.add_zero] at eq
      have rest : Safe xs es := fun a h => safe a (List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)
      obtain ⟨d,c,next⟩ := ih later rest
      simp only [total,step,d,c,paid,got,Nat.add_zero,next,eq,true_and]
  obtain ⟨paid,got,eq⟩ := amounts
  exact ⟨ok,paid,got,eq,by rw [NativeStored.balance ok k,eq]⟩

theorem split (ok : replay es l = .ok v) (safe : Safe xs es) (cut : es = pre ++ post) :
    ∃ mid, replay pre l = .ok mid ∧ replay post mid = .ok v ∧
      ∀ k : AssetKey, k.account ∈ xs → Fixed k l pre mid ∧ Fixed k mid post v := by
  rw [cut,Iroha.replay_append] at ok
  cases first : replay pre l with
  | error => rw [first] at ok; contradiction
  | ok mid =>
    rw [first] at ok
    rw [cut,Safe,List.filter_append] at safe
    exact ⟨mid,rfl,ok,fun _ listed =>
      ⟨fixed first (fun a h => safe a (List.mem_append_left _ h)) listed,
       fixed ok (fun a h => safe a (List.mem_append_right _ h)) listed⟩⟩

end SoraSwap.NativeEscrowLedger


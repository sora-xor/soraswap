/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Provenance

/-!
Recover the journal position for an actual positive debit, including
side effects between principal instructions. A zero auxiliary allowance
is needed only at this key.
-/
namespace SoraSwap.NativeC10DebitPosition
open Iroha (AssetKey LedgerEvent replay)
open NativePosting (Tagged selected full Reconciled auxiliary)
open Native (debit total)
open NativeWallet (paid volume)
open NativeC10Settlement (Settlement tagged)
open NativeProgram (Store)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeScale (Layout)

/-- Number of principal entries preceding an offset in the physical trace. -/
def rank (xs : List Tagged) (offset : Nat) := (selected (xs.take offset)).length

variable {l u v : Iroha.Ledger} {xs : List Tagged} {k : AssetKey}
  {pre post : List LedgerEvent} {e : LedgerEvent}

theorem split (all : Reconciled l xs v) (zero : auxiliary debit k l xs = 0)
    (cut : full xs = pre ++ e :: post) (prior : replay pre l = .ok u)
    (charged : 0 < debit u k e) :
    ∃ left right, xs = left ++ (true,e) :: right ∧ full left = pre ∧ full right = post ∧
      (selected left).length = rank xs pre.length ∧
      debit u k e = paid k e ∧ debit u k e ≤ u.amount k ∧
      total debit k l pre = volume (paid k) (selected left) := by
  obtain ⟨left,rest,events,first,last⟩ := List.map_eq_append_iff.mp cut
  obtain ⟨⟨flag,event⟩,right,rfl,same,final⟩ := List.map_eq_cons_iff.mp last
  change event = e at same
  subst event
  have len : pre.length = left.length := by rw [← first,List.length_map]
  obtain ⟨before,after,start,step,_,bound⟩ := NativePosting.position all events
  have initial := start.replayed
  change full left = pre at first
  rw [first,prior] at initial
  cases initial
  obtain ⟨_,enough,_,side⟩ := bound k
  have yes : flag = true := by
    cases flag with
    | false =>
      have cost := side rfl
      omega
    | true => rfl
  subst flag
  have kind : NativeWallet.principal e := by
    apply all.kind
    rw [events,NativePosting.selected_append]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨_,_,_,sum⟩ := NativePosting.cut all events
  have pay := sum debit k
  have no : auxiliary debit k l left = 0 := by omega
  refine ⟨left,right,events,first,final,?_,NativePosting.charge u k e kind,enough,?_⟩
  · rw [rank,len,events,List.take_left]
  · rw [← first,start.debits,no,Nat.add_zero]

variable {n : Nat} {m : Layout n} {w z : Store} {rows : List (MultiSigner.Row n)}
  {rs : List Row} {final : Ledger.State n} {log : List LedgerEvent}

def principal (m : Layout n) (rows : List (MultiSigner.Row n)) :=
  (rows.map MultiSigner.Row.op).map m.event

structure At (m : Layout n) (w : Store) (rs : List Row) (rows : List (MultiSigner.Row n))
    (k : AssetKey) (pre : List LedgerEvent) (u : Iroha.Ledger) (e : LedgerEvent)
    (before : List (MultiSigner.Row n)) (row : MultiSigner.Row n)
    (after : List (MultiSigner.Row n)) : Prop where
  journal : rows = before ++ row :: after
  index : before.length = rank (tagged rs) pre.length
  event : m.event row.op = e
  exactAmount : paid k (m.event row.op) = debit u k e
  positive : 0 < paid k (m.event row.op)
  funded : debit u k e ≤ u.amount k
  earlier : total debit k w.numeric.ledger pre = volume (paid k) (principal m before)

theorem position (h : Settlement m w z final (rows.map MultiSigner.Row.op) rs)
    (posted : log = trace (segments rs))
    (zero : auxiliary debit k w.numeric.ledger (tagged rs) = 0)
    (cut : log = pre ++ e :: post) (prior : replay pre w.numeric.ledger = .ok u)
    (charged : 0 < debit u k e) :
    ∃ before row after, At m w rs rows k pre u e before row after := by
  have events : full (tagged rs) = pre ++ e :: post := by
    rw [tagged,NativePosting.full_mark,← posted,cut]
  obtain ⟨left,right,path,_,_,offset,actual,enough,cost⟩ := split h.ledger zero events prior charged
  have ordered := h.ordered.symm
  rw [path,NativePosting.selected_append,List.map_map] at ordered
  change _ = selected left ++ e :: selected right at ordered
  obtain ⟨before,rest,rows,head,tail⟩ := List.map_eq_append_iff.mp ordered
  obtain ⟨row,after,rfl,same,_⟩ := List.map_eq_cons_iff.mp tail
  change m.event row.op = e at same
  refine ⟨before,row,after,rows,?_,same,by rw [same,actual],by rwa [same,← actual],enough,?_⟩
  · rw [← offset,← head,List.length_map]
  · rw [principal,List.map_map,head,cost]

/-- Even equal consecutive physical debits cannot be explained by one
principal index. Other keys are allowed to have auxiliary activity. -/
theorem strict (all : Reconciled l xs v) (zero : auxiliary debit k l xs = 0)
    (cut : full xs = pre ++ e :: post) (prior : replay pre l = .ok u)
    (charged : 0 < debit u k e) {j : Nat} (later : pre.length < j) :
    rank xs pre.length < rank xs j := by
  obtain ⟨left,right,path,first,_,offset,_⟩ := split all zero cut prior charged
  have le : left.length < j := by simpa [← first,full] using later
  rw [← offset,rank,path,List.take_append,List.take_of_length_le (Nat.le_of_lt le),List.take_cons (by omega),
    NativePosting.selected_append,List.length_append]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem unique {before other after tail : List (MultiSigner.Row n)} {row alt : MultiSigner.Row n}
    (a : At m w rs rows k pre u e before row after)
    (b : At m w rs rows k pre u e other alt tail) :
    before = other ∧ row = alt ∧ after = tail := by
  have len := a.index.trans b.index.symm
  have eq : before = other := by
    have h := congrArg (List.take before.length) (a.journal.symm.trans b.journal)
    simp only [List.take_left] at h
    rw [len,List.take_left] at h
    exact h
  subst other
  exact ⟨rfl,List.cons.inj (List.append_cancel_left (a.journal.symm.trans b.journal))⟩

end SoraSwap.NativeC10DebitPosition

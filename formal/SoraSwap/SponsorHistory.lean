/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorSettlement

/-! Consecutive sponsored movements in a fixed custody layout. Each
row carries a quote snapshot, a signing ceiling and the actual host
decisions. The execution book evolves separately from quote snapshots.
Budget terms may change between rows. -/
namespace SoraSwap.SponsorHistory

open SigningFiles (Bytes)
open ManifestFees (Canonical total)
open SponsorPolicy (Request Policy)
open SponsorCapacity (Book Window keys)
open SponsorPayment (Host Store Paid)
open SponsorPool (Backed)
open SponsorAdmission (accepts covered)
open FeeLimits (Bill charges part)
open FeeLedger (Layout)

variable {n : Nat}

structure Row (n : Nat) where
  host : Host n
  request : Request
  admission : Policy
  snapshot : Book
  quote : Bill
  actual : Bill

def cost (a : Bytes) (x : Row n) := total a (charges x.actual)

def byProgram (p a : Bytes) (x : Row n) :=
  if x.request.program = p then cost a x else 0

def counted (p a : Bytes) (w : Window) (x : Row n) :=
  let q := x.request
  let budget := x.host.terms.lookup q.program q.revision a
  if budget.any (fun b => (keys q b).contains w) then byProgram p a x else 0

def destroyed (a : Bytes) (x : Row n) := part x.actual.nexusAsset a x.actual.nexusAmount

structure Verified (l : Layout n) (ps : List Bytes) (s : Store n) (x : Row n)
    (u : Store n) : Prop where
  layout : x.host.layout = l
  listed : x.request.program ∈ ps
  canonical : Canonical x.request.intent.limits
  admitted : accepts x.admission x.host.terms x.request x.snapshot x.quote
  bounded : covered x.quote x.actual
  paid : Paid x.host x.request s x.actual u

inductive History (l : Layout n) (ps : List Bytes) : Store n → List (Row n) → Store n → Prop
  | nil (s) : History l ps s [] s
  | cons {s u v x xs} : Verified l ps s x u → History l ps u xs v → History l ps s (x :: xs) v

variable {l : Layout n} {ps : List Bytes} {s u : Store n} {x : Row n} {xs : List (Row n)}

theorem transaction (ok : Verified l ps s x u) (a : Bytes) (pos : 0 < cost a x) :
    ∃ b, x.host.terms.lookup x.request.program x.request.revision a = some b ∧
      cost a x ≤ b.transaction ∧ cost a x ≤ total a x.request.intent.limits ∧
      b.reserve ≤ (u.book x.request.program a).vault ∧
      ∀ w k, (w,k) ∈ SponsorCapacity.windows x.request b →
        (u.book x.request.program a).spent w ≤ k := by
  obtain ⟨_,b,budget,tx,_⟩ := SponsorAdmission.ceiling ok.admitted ok.bounded a pos
  obtain ⟨_,c,used,floor,remaining⟩ := SponsorFlows.last ok.paid.debits (SponsorAdmission.positive pos)
  have eq := Option.some.inj (budget.symm.trans used)
  subst c
  exact ⟨b,budget,tx,SponsorAdmission.signed ok.admitted ok.bounded ok.canonical a,floor,remaining⟩

theorem counter (ok : Verified l ps s x u) (p a : Bytes) (w : Window) :
    (u.book p a).spent w = (s.book p a).spent w + counted p a w x := by
  by_cases eq : x.request.program = p
  · subst p
    cases h : x.host.terms.lookup x.request.program x.request.revision a with
    | none =>
      have untouched : ∀ y ∈ charges x.actual, y.asset ≠ a := by
        intro y mem same
        obtain ⟨_,b,found,_⟩ := SponsorFlows.last ok.paid.debits ⟨y,mem,same⟩
        rw [h] at found; contradiction
      rw [SponsorFlows.away ok.paid.debits (p := x.request.program) (.inr untouched)]
      simp [counted,h]
    | some b =>
      rw [SponsorFlows.counters ok.paid.debits h]
      simp [counted,h,byProgram,cost]
  · rw [SponsorFlows.away ok.paid.debits (a := a) (.inl (Ne.symm eq))]
    simp [counted,byProgram,eq]

theorem posting (ok : Verified l ps s x u) (p a : Bytes) :
    (u.book p a).vault + byProgram p a x = (s.book p a).vault := by
  unfold byProgram
  split
  · rename_i same
    subst p
    exact SponsorFlows.funds ok.paid.debits a
  · rename_i other
    rw [SponsorFlows.away ok.paid.debits (a := a) (.inl (Ne.symm other)),Nat.add_zero]

theorem totals (ok : History l ps s xs u) (p a : Bytes) (w : Window) :
    (u.book p a).vault + (xs.map (byProgram p a)).sum = (s.book p a).vault ∧
    (u.book p a).spent w = (s.book p a).spent w + (xs.map (counted p a w)).sum ∧
    u.ledger.supply (l.index a) + (xs.map (destroyed a)).sum = s.ledger.supply (l.index a) := by
  induction ok with
  | nil => simp
  | cons h _ ih =>
    have v := posting h p a
    have k := counter h p a w
    have z := (FeeLedger.accounting h.paid.movement a l.gasPayer).2
    rw [h.layout] at z
    simp only [List.map_cons,List.sum_cons,destroyed] at ih ⊢
    omega

theorem backing (ok : History l ps s xs u) (unique : ps.Nodup) {extra : Bytes → Nat}
    (pool : Backed l ps extra s) (supply : Ledger.Backed s.ledger) :
    Backed l ps extra u ∧ Ledger.Backed u.ledger := by
  induction ok with
  | nil => exact ⟨pool,supply⟩
  | cons h _ ih =>
    apply ih _ (FeeLedger.backed h.paid.movement supply)
    rw [← h.layout] at pool ⊢
    exact SponsorPool.preserved h.paid unique h.listed pool

theorem isolated (ok : History l ps s xs u) (a : Bytes) (i : Fin n)
    (other : i ≠ l.gasPayer) :
    s.ledger.balance (l.index a) i ≤ u.ledger.balance (l.index a) i := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons h _ ih =>
    have k := (FeeLedger.accounting h.paid.movement a i).1
    have slot := h.paid.slot
    rw [h.layout] at k slot
    simp only [FeeLedger.paid,FeeLedger.storage,← slot,ite_eq_right other,ite_self,Nat.add_zero] at k
    omega

end SoraSwap.SponsorHistory

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionDelivery

/-! A contiguous sequence of terminal network rejections within one
frozen source plan. Only fee effects may separate the ledger snapshots.
Asset indices and scoped owners stay fixed. Payer slots may vary. -/
namespace SoraSwap.RejectionSequence

open SigningFiles (Bytes)
open RejectionDelivery (Observation Bound)
open RejectionOutput (Report)
open RejectionSource (Source)
open FeeLedger (Layout)
open FeeOwner (balance)
open Ledger (State Backed)

variable {n : Nat}

abbrev Plan := Nat → Option Source

def consume (f : Plan) (i : Nat) : Plan := fun j => if j = i then none else f j

structure Row (n : Nat) where
  input : Observation n
  result : Report n

def position (r : Row n) := r.input.source.owner.ordinal

def cap (who a : Bytes) (r : Row n) :=
  if r.input.source.authority = who ∧ r.result.paid.isSome then
    ManifestFees.total a r.input.source.intent.limits else 0

def burn (a : Bytes) (r : Row n) :=
  RejectionAudit.asset r.input.layout r.result.output.receipt a

structure Entry (l : Layout n) (f : Plan) (s : State n) (r : Row n) : Prop where
  frozen : f (position r) = some r.input.source
  linked : Bound r.input r.result
  before : r.input.initial = s
  indices : r.input.layout.index = l.index
  owners : r.input.layout.owner = l.owner

inductive Chain (l : Layout n) : Plan → State n → List (Row n) → Plan → State n → Prop
  | nil (f s) : Chain l f s [] f s
  | next {f s r rs g t} : Entry l f s r →
      Chain l (consume f (position r)) r.result.ledger rs g t →
      Chain l f s (r :: rs) g t

variable {l : Layout n} {f g : Plan} {s t : State n} {r : Row n} {rs : List (Row n)}

theorem admitted (ok : Chain l f s rs g t) (mem : r ∈ rs) :
    f (position r) = some r.input.source := by
  induction ok with
  | nil => contradiction
  | next h _ ih =>
    rcases List.mem_cons.mp mem with eq | rest
    · subst r; exact h.frozen
    have used := ih rest
    unfold consume at used
    split at used <;> first | contradiction | exact used

theorem consumed (ok : Chain l f s rs g t) (i : Nat) :
    g i = if i ∈ rs.map position then none else f i := by
  induction ok with
  | nil => simp
  | next h _ ih => simp only [ih,List.map_cons,List.mem_cons,consume]; split <;> grind

theorem unique (ok : Chain l f s rs g t) : (rs.map position).Nodup := by
  induction ok with
  | nil => simp
  | next h tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro mem
    obtain ⟨x,inRows,same⟩ := List.mem_map.mp mem
    simpa [consume,same] using admitted tail inRows

theorem budget (ok : Entry l f s r) (who a : Bytes) :
    balance l who s a ≤ balance l who r.result.ledger a + cap who a r := by
  obtain ⟨safe,done⟩ := RejectionDelivery.reported ok.linked
  rw [← ok.before]
  unfold balance FeeOwner.sum
  rw [← ok.indices,← ok.owners]
  change balance r.input.layout who r.input.initial a ≤
    balance r.input.layout who r.result.ledger a + cap who a r
  rcases done with no | ⟨p,paid⟩
  · rw [no.1]; exact Nat.le_add_right ..
  by_cases same : r.input.source.authority = who
  · subst who
    simp only [cap,paid.actual,Option.isSome_some,and_self,ite_true]
    exact safe.loss a
  · have bound (i : Fin n) (own : r.input.layout.owner i = who) :
        r.input.initial.balance (r.input.layout.index a) i ≤
        r.result.ledger.balance (r.input.layout.index a) i :=
      safe.others i (fun h => same (h.symm.trans own)) a
    apply Nat.le_add_right_of_le
    unfold balance FeeOwner.sum
    induction List.finRange n with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ ih
      split
      · exact bound i (by assumption)
      · exact Nat.le_refl _

theorem aggregate (ok : Chain l f s rs g t) (who a : Bytes) :
    (Backed s → Backed t) ∧
    balance l who s a ≤ balance l who t a + (rs.map (cap who a)).sum ∧
    t.supply (l.index a) + (rs.map (burn a)).sum = s.supply (l.index a) := by
  induction ok with
  | nil => simp
  | @next f s r rs g t h tail ih =>
    have safe := (RejectionDelivery.reported h.linked).1
    have first := budget h who a
    have eq : r.result.ledger.supply (r.input.layout.index a) + burn a r =
        r.input.initial.supply (r.input.layout.index a) := safe.burned a
    rw [h.before,h.indices] at eq
    refine ⟨fun hs => ih.1 (safe.backing (h.before.symm ▸ hs)),?_⟩
    simp only [List.map_cons,List.sum_cons]
    omega

theorem untouched (ok : Chain l f s rs g t) (who a : Bytes)
    (other : ∀ x ∈ rs, x.input.source.authority ≠ who ∨ x.result.paid = none) :
    balance l who s a ≤ balance l who t a := by
  have zero : (rs.map (cap who a)).sum = 0 := by
    clear ok
    induction rs with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (fun y h => other y (List.mem_cons_of_mem _ h))
      rcases other x List.mem_cons_self with diff | empty <;>
        simp only [List.map_cons,List.sum_cons,tail] <;> simp_all [cap]
  simpa [zero] using (aggregate ok who a).2.1

end SoraSwap.RejectionSequence

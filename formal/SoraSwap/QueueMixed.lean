/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueuePool
import SoraSwap.QueuePayers

/-! A publication can alternate direct and program payments. Both retire
IDs from one store. A direct payment must leave the program book intact.
A program payment uses the same ledger as every direct payment. -/
namespace SoraSwap.QueueMixed

open SigningFiles (Bytes)
open QueueStore (Store Valid release)
open QueueRows (Hold ids total cost)
open QueueAuthority (key)
open FeeLedger (Layout)

variable {n : Nat}

inductive Entry (n : Nat) where
  | direct (x : QueuePayers.Row n)
  | program (id : Nat) (x : SponsorHistory.Row n)

def id : Entry n → Nat
  | .direct x => x.id
  | .program i _ => i

def hold : Entry n → Hold
  | .direct x => QueuePayers.charges x
  | .program _ x => (QueueSettlement.quote x).charges

def direct (a : Bytes) (i : Fin n) : Entry n → Nat
  | .direct x => QueuePayers.spent a i x
  | .program _ _ => 0

def credit (a : Bytes) (i : Fin n) : Entry n → Nat
  | .direct x => QueuePayers.credit a i x
  | .program _ x => FeeLedger.received x.host.layout none x.actual a i

def burned (a : Bytes) : Entry n → Nat
  | .direct x => QueuePayers.burned a x
  | .program _ x => SponsorHistory.destroyed a x

def publish (s : Store) (xs : List (Entry n)) := QueueLifecycle.clear s (xs.map id)

inductive Step (l : Layout n) (ps : List Bytes) (s : Store) (b : SponsorPayment.Store n) :
    Entry n → SponsorPayment.Store n → Prop
  | direct {x c} : QueuePayers.Paid l s b.ledger x c →
      Step l ps s b (.direct x) ⟨b.book,c⟩
  | program {i x c} : QueueSettlement.Linked s i x → SponsorHistory.Verified l ps b x c →
      Step l ps s b (.program i x) c

inductive Batch (l : Layout n) (ps : List Bytes) :
    Store → SponsorPayment.Store n → List (Entry n) → SponsorPayment.Store n → Prop
  | nil (s b) : Batch l ps s b [] b
  | cons {s b mid c e xs} : Step l ps s b e mid → Batch l ps (release s (id e)) mid xs c →
      Batch l ps s b (e :: xs) c

variable {l : Layout n} {ps : List Bytes} {s : Store} {b c : SponsorPayment.Store n}
    {e : Entry n} {xs ys : List (Entry n)}

theorem lookup (ok : Step l ps s b e c) : s.live.lookup (id e) = some (hold e) := by
  cases ok with
  | direct paid => exact paid.held
  | program linked _ => exact linked

theorem bound (ok : Step l ps s b e c) (a : Bytes) (i : Fin n) :
    direct a i e ≤ cost (hold e) (key a i) := by
  cases ok with
  | direct paid => exact (QueuePayers.ceilings paid a i).1
  | program => exact Nat.zero_le _

theorem present (ok : Batch l ps s b xs c) (j : Nat) (mem : j ∈ xs.map id) :
    j ∈ ids s.live := by
  induction ok with
  | nil => contradiction
  | cons step _ ih =>
    rcases List.mem_cons.mp mem with same | rest
    · subst j
      exact Classical.byContradiction fun gone => by
        have read := lookup step
        rw [QueueRows.miss.mpr gone] at read
        contradiction
    · have inside := ih rest
      rw [QueueStore.remaining] at inside
      exact (List.filter_sublist.map Prod.fst).subset inside

theorem distinct (ok : Batch l ps s b xs c) : (xs.map id).Nodup := by
  induction ok with
  | nil => simp
  | cons _ tail ih =>
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih⟩
    have inside := present tail _ mem
    rw [QueueStore.remaining] at inside
    exact QueueRows.erased _ _ inside

theorem split (ok : Batch l ps s b (xs ++ ys) c) :
    ∃ mid, Batch l ps s b xs mid ∧ Batch l ps (publish s xs) mid ys c := by
  induction xs generalizing s b with
  | nil => exact ⟨b,.nil _ _,ok⟩
  | cons e es ih =>
    cases ok with
    | cons step rest =>
      obtain ⟨mid,left,right⟩ := ih rest
      exact ⟨mid,.cons step left,right⟩

theorem backed (ok : Batch l ps s b xs c) (prior : Ledger.Backed b.ledger) :
    Ledger.Backed c.ledger := by
  induction ok with
  | nil => exact prior
  | cons step _ ih =>
    apply ih
    cases step with
    | direct paid => exact FeeLedger.backed paid.movement prior
    | program _ verified => exact FeeLedger.backed verified.paid.movement prior

theorem supply (ok : Batch l ps s b xs c) (a : Bytes) :
    c.ledger.supply (l.index a) + (xs.map (burned a)).sum = b.ledger.supply (l.index a) := by
  induction ok with
  | nil => simp
  | cons step _ ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_comm (burned a _),← Nat.add_assoc,ih]
    cases step with
    | direct paid =>
      have law := (FeeLedger.accounting paid.movement a l.gasPayer).2
      rw [paid.assets] at law
      exact law
    | program _ verified =>
      have law := (FeeLedger.accounting verified.paid.movement a l.gasPayer).2
      rw [verified.layout] at law
      exact law

end SoraSwap.QueueMixed

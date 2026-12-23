/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmRules

/-! Stitch paid DLMM calls on the entire pool state. A prefix fixes the
exact starting inventory and ledger of the next call. The policy can
change with the signer, including the ticket and price snapshot. -/
namespace SoraSwap.DlmmSeries
open LiquidityPosted (Manager State Ready)
open DlmmReturn (Notice)
open DlmmPayment (Paid)
open PostedHistory (Batch batch Policy)
open MultiSigner (Call)

variable {n : Nat} {c : Manager n} {s t u v z : State n} {d : Policy n} {x : Call n}
    {rs left right : List (Notice n)} {r a b : Notice n}
    {bs pre post : List (Batch n)} {i : Nat}

inductive Chain (c : Manager n) : State n → List (Batch n) → List (Notice n) → State n → Prop
  | nil {s : State n} (ok : Ready c s) : Chain c s [] [] s
  | cons {s t z : State n} {bs : List (Batch n)} {rs : List (Notice n)} {r : Notice n}
      {d : Policy n} {x : Call n} (paid : Paid d c s t x r) (active : x.inv.ops ≠ [])
      (tail : Chain c t bs rs z) : Chain c s (batch x :: bs) (r :: rs) z

def principal (bs : List (Batch n)) := bs.flatMap Batch.ops

theorem endpoints (run : Chain c s bs rs z) :
    Ready c s ∧ Ready c z ∧ bs.length = rs.length ∧
    FundingJournal.Journal s.ledger z.ledger (principal bs) := by
  induction run with
  | nil ok => exact ⟨ok,ok,rfl,FundingJournal.empty _⟩
  | cons paid _ _ ih => exact ⟨paid.prior,ih.2.1,congrArg Nat.succ ih.2.2.1,
      FundingJournal.append paid.funding.journal ih.2.2.2⟩

theorem cut (run : Chain c s bs rs z) (k : Nat) :
    ∃ m, Chain c s (bs.take k) (rs.take k) m ∧ Chain c m (bs.drop k) (rs.drop k) z := by
  induction run generalizing k with
  | nil ok => simp only [List.take_nil,List.drop_nil]; exact ⟨_,.nil ok,.nil ok⟩
  | cons paid active tail ih =>
    cases k with
    | zero => exact ⟨_,.nil paid.prior,.cons paid active tail⟩
    | succ j =>
      obtain ⟨m,one,two⟩ := ih j
      exact ⟨m,.cons paid active one,two⟩

theorem segment (run : Chain c s bs rs z) (i k : Nat) :
    ∃ u v, Chain c s (bs.take i) (rs.take i) u ∧
      Chain c u ((bs.drop i).take k) ((rs.drop i).take k) v ∧
      Chain c v (bs.drop (i+k)) (rs.drop (i+k)) z := by
  obtain ⟨u,head,rest⟩ := cut run i
  obtain ⟨v,mid,last⟩ := cut rest k
  rw [List.drop_drop,List.drop_drop] at last
  exact ⟨u,v,head,mid,last⟩

theorem indexed (run : Chain c s bs rs z) (hit : rs[i]? = some r) :
    ∃ u v d x, Chain c s (bs.take i) (rs.take i) u ∧ bs[i]? = some (batch x) ∧
      Paid d c u v x r ∧ x.inv.ops ≠ [] ∧ DlmmRules.Trade d c u v x r ∧ 0 < r.result ∧
      Chain c v (bs.drop (i+1)) (rs.drop (i+1)) z := by
  induction run generalizing i with
  | nil => simp at hit
  | cons paid active tail ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,_,_,_,.nil paid.prior,rfl,paid,active,DlmmRules.trade paid,
        DlmmRules.positive paid active,tail⟩
    | succ j =>
      obtain ⟨_,_,_,_,first,eq,one,ok,bound,pos,last⟩ := ih (i := j) hit
      exact ⟨_,_,_,_,.cons paid active first,eq,one,ok,bound,pos,last⟩

theorem noRepeat (run : Chain c s bs rs z) {name : String}
    (first : rs[i]? = some a) (second : rs[i+1]? = some b)
    (one : DlmmRules.claim a.ticket = some name) : DlmmRules.claim b.ticket ≠ some name := by
  obtain ⟨_,_,_,_,_,_,paid,_,_,_,rest⟩ := indexed run first
  have next : (rs.drop (i+1))[0]? = some b := by simpa using second
  generalize rs.drop (i+1) = ys at rest next
  generalize bs.drop (i+1) = xs at rest
  cases rest with
  | nil => contradiction
  | cons pay active _ =>
    cases Option.some.inj next
    exact fun two => active (DlmmRules.noRepeat paid pay one two)

end SoraSwap.DlmmSeries

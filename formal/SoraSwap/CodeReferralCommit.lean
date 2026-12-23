/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralPlan

/-! Stage the decoded writes. A failed guard or ledger step rolls back
both the ledger and the entire referral book. -/
namespace SoraSwap.CodeReferralCommit
open CodeReferralSelect (input base unit aligned Frame)
open CodeReferralExecution (Proposal preview)
open CodeReferralPlan (plan enroll distribute)
open CodeReferralHistory (Attempt permitted payment line)
open ReferralExecution (Config Registry Rows parentOK blank allocate)
open CodePolicy (Loaded)

variable {n m : Nat}

def proposal (file : CodeImage.File) (digits : Option Nat) (c : Config n)
    (s : Registry n m) (a : Attempt n m) :=
  if permitted a then preview file (input digits c s.book a) else none

def post (auth : Ledger.Admit n) (l : Ledger.State n) (p : Proposal n m) :
    Option (Registry n m) :=
  (Ledger.run auth l p.op.toList).map fun t => ⟨t,p.book⟩

def execute (file : CodeImage.File) (digits : Option Nat) (c : Config n)
    (s : Registry n m) (a : Attempt n m) :=
  (proposal file digits c s a).bind (post a.auth s.ledger)

def commit (file : CodeImage.File) (digits : Option Nat) (c : Config n)
    (s : Registry n m) (a : Attempt n m) :=
  (execute file digits c s a).getD s

variable {x : Loaded} {digits : Option Nat} {c : Config n}
  {s t : Registry n m} {a : Attempt n m} {p : Proposal n m}

theorem role :
    permitted a = if (input digits c s.book a).method.mask = 1 then a.assetOps else a.entry := by
  rcases a with ⟨_,_,_|_|_,_,_,_⟩
  · rename_i parent; cases parent <;> rfl
  all_goals rfl

theorem proposed (ok : CodeReferralImage.Checked x) :
    proposal x.file digits c s a =
      if permitted a then plan (input digits c s.book a) else none := by
  simp only [proposal,CodeReferralPlan.proposed ok]

theorem precision (ticks : c.tick = unit digits) (q : Nat) :
    aligned digits q ↔ c.tick ∣ q := by
  rw [ticks,← ReferralExecution.precision]
  simp only [aligned,Pricing.down,Nat.mul_one]

theorem planned (ticks : c.tick = unit digits) (rows : Rows c s.book) :
    (plan (input digits c s.book a)).bind (post a.auth s.ledger) =
      ReferralExecution.execute c a.auth s a.member a.actor a.call := by
  obtain ⟨actor,i,call,entry,assetOps,auth⟩ := a
  cases call with
  | bind parent =>
    have fresh : (s.book i).owner = none → (s.book i).parent = none :=
      fun h => by rw [rows.absent i h]; rfl
    cases parent <;> by_cases present : (s.book i).owner = none <;>
      simp [input,base,plan,CodeReferralPlan.bind,CodeReferralPlan.link,enroll,Frame.row,
        ReferralExecution.execute,parentOK,present,post,Ledger.run,blank]
    · rw [fresh present]
    · split <;> rfl
  | accrue q found =>
    simp [input,base,plan,CodeReferralPlan.accrue,Frame.row,precision ticks,ReferralExecution.execute]
    split
    · simp [post,Ledger.run,distribute,Frame.row,Frame.left,Frame.portion,
        allocate,ReferralExecution.split,ticks]
      rfl
    · rfl
  | claim =>
    by_cases allow : (s.book i).owner = some actor ∧ 0 < (s.book i).pending ∧
        c.threshold ≤ (s.book i).pending ∧ c.treasury ≠ actor <;>
      simp [input,base,plan,CodeReferralPlan.claim,Frame.row,ReferralExecution.execute,
        allow,post,Ledger.run]

theorem posted (ok : CodeReferralImage.Checked x) (ticks : c.tick = unit digits)
    (rows : Rows c s.book) :
    execute x.file digits c s a = CodeReferralHistory.execute c s a := by
  rw [execute,proposed ok,CodeReferralHistory.execute]
  split
  · exact planned ticks rows
  · rfl

theorem rejected (fail : proposal x.file digits c s a = none ∨
    ∃ q, proposal x.file digits c s a = some q ∧ Ledger.run a.auth s.ledger q.op.toList = none) :
    execute x.file digits c s a = none ∧ commit x.file digits c s a = s := by
  rcases fail with fail | ⟨q,h,fail⟩ <;> simp [commit,execute,post, *]

private theorem unpack {b : Prop} [Decidable b] {u : Proposal n m}
    (seen : (if b then some u else none) = some p) : u = p := by
  split at seen <;> cases seen
  rfl

theorem effects (ok : CodeReferralImage.Checked x)
    (seen : proposal x.file digits c s a = some p) :
    p.op.toList = payment c (line s a) := by
  rw [proposed ok] at seen
  split at seen <;> try contradiction
  obtain ⟨actor,i,call,entry,assetOps,auth⟩ := a
  cases call with
  | bind parent =>
    cases parent
    · simp [input,base,plan,CodeReferralPlan.bind] at seen
      rw [← unpack seen]; rfl
    · simp [input,base,plan,CodeReferralPlan.link] at seen
      rw [← unpack seen]; rfl
  | accrue =>
    simp [input,base,plan,CodeReferralPlan.accrue] at seen
    rw [← unpack seen]; rfl
  | claim =>
    simp [input,base,plan,CodeReferralPlan.claim] at seen
    rw [← unpack seen]; rfl

theorem applied (ok : CodeReferralImage.Checked x) (success : execute x.file digits c s a = some t) :
    permitted a ∧ ∃ q, preview x.file (input digits c s.book a) = some q ∧
      proposal x.file digits c s a = some q ∧ q.book = t.book ∧
      q.op.toList = payment c (line s a) ∧
      Ledger.run a.auth s.ledger q.op.toList = some t.ledger := by
  obtain ⟨q,seen,done⟩ := Option.bind_eq_some_iff.mp success
  have grant := seen
  simp [proposal] at grant
  obtain ⟨l,run,rfl⟩ := Option.map_eq_some_iff.mp done
  exact ⟨grant.1,q,grant.2,seen,rfl,effects ok seen,run⟩

end SoraSwap.CodeReferralCommit

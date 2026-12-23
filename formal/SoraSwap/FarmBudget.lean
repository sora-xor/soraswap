/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmCalls
import SoraSwap.SignedBudget

/-!
A spending bound for a particular non-treasury farm wallet. Interleave the
successful payment calls from FarmCalls with signing observations. A missing
tag or mismatched decoded amount on that wallet's deposits is an explicit
alternative. Payments by other people need no tag for this bound.
-/
namespace SoraSwap.FarmBudget

open FarmCustody (Venue)
open FarmJournal (Method Labels Payment call operation)
open TimedHistory (Signer Step Timed calls ledger journal)
open SignedHistory (Call Row amount)
open SignedBudget (gross charges released Reuse Alternative Posted)
open SignerTimeline (Population)
open CanonicalRequest (Request)
open Ledger (State Asset)
open AssetAccess (Entry)

variable {n : Nat} {p : Population}

/-- Decode the relevant method and its principal amount in ledger units.
    This must use the authentic payload codec for the system in question. -/
abbrev Decode := Request → Option (Method × Nat)

def limit (v : Venue n) (a : Asset) (decode : Decode) (req : Request) : Nat :=
  match decode req with
  | some (.stake,q) => if v.principal = a then q else 0
  | some (.fund,q) => if v.reward = a then q else 0
  | _ => 0

def Matches (decode : Decode) (y : Payment n) (x : Call n) : Prop :=
  ∃ req, x.tag = some req ∧ decode req.val = some (y.method,y.amount)

def Mismatch (labels : Labels) (v : Venue n) (wallet : Fin n) (decode : Decode)
    (ys : List (Payment n)) (cs : List (Call n)) : Prop :=
  ∃ x ∈ cs, ∃ y ∈ ys, x.inv = call labels v y ∧ y.caller = wallet ∧
    (y.method = .stake ∨ y.method = .fund) ∧ ¬ Matches decode y x

variable {labels : Labels} {v : Venue n} {wallet : Fin n} {decode : Decode}
  {ys : List (Payment n)} {cs : List (Call n)} {xs : List (Step p n)}
  {s : State n} {a : Asset} {who : Signer}

def Covered (a : Asset) (v : Venue n) (wallet : Fin n) (decode : Decode) (cs : List (Call n)) :=
  ∀ x ∈ cs,
    amount false true a wallet (x.inv.ops.map (Row.mk x.tag x.inv.entry)) = 0 ∧
    ∀ req, x.tag = some req → gross a wallet x ≤ limit v a decode req.val

/-- Payouts can only debit the treasury. Only a stake or reward top-up
    by the selected wallet needs to draw on a signed limit. -/
theorem covered (away : wallet ≠ v.treasury)
    (same : cs.map Call.inv = ys.map (call labels v))
    (bound : ¬ Mismatch labels v wallet decode ys cs) :
    Covered a v wallet decode cs := by
  intro x mem
  have inList : x.inv ∈ ys.map (call labels v) :=
    same ▸ List.mem_map_of_mem (f := Call.inv) mem
  obtain ⟨y,payment,eq⟩ := List.mem_map.mp inList
  by_cases own : y.caller = wallet ∧ (y.method = .stake ∨ y.method = .fund)
  · have valid : Matches decode y x := by
      apply Classical.byContradiction
      exact fun bad => bound ⟨x,mem,y,payment,eq.symm,own.1,own.2,bad⟩
    obtain ⟨req,tag,read⟩ := valid
    refine ⟨by simp [amount,tag,← eq,call],?_⟩
    intro r attached
    obtain rfl := Option.some.inj (tag.symm.trans attached)
    rcases own.2 with st | st <;>
      simp [gross,amount,tag,← eq,call,operation,st,SignedHistory.movement,
            Ledger.debit,Ledger.credit,own.1,away,limit,read]
  · have noStake (h : y.method = .stake ∨ y.method = .fund) : wallet ≠ y.caller :=
      fun eq => own ⟨eq.symm,h⟩
    cases action : y.method
    · have other := noStake (.inr action)
      simp [gross,amount,← eq,call,operation,action,SignedHistory.movement,Ledger.debit,other]
    · have other := noStake (.inl action)
      simp [gross,amount,← eq,call,operation,action,SignedHistory.movement,Ledger.debit,other]
    · simp [gross,amount,← eq,call,operation,action,SignedHistory.movement,Ledger.debit,away]
    · simp [gross,amount,← eq,call,operation,action,SignedHistory.movement,Ledger.debit,away]

theorem untagged (ok : Covered a v wallet decode cs) :
    amount false true a wallet (SignedHistory.log s cs) = 0 := by
  induction cs generalizing s with
  | nil => rfl
  | cons x cs ih =>
    have rest : Covered a v wallet decode cs := fun y mem => ok y (List.mem_cons_of_mem _ mem)
    rw [SignedHistory.log]
    cases Ledger.run x.inv.auth s x.inv.ops with
    | none => exact ih rest
    | some t =>
      have head := (ok x List.mem_cons_self).1
      have tail := ih (s := t) rest
      simp only [amount,List.map_append,List.sum_append] at head tail ⊢
      rw [head,tail,Nat.zero_add]

/-- Each exception concerns this wallet. An alternative to an exact
    browser release is tied to a positive debit and its invocation prefix. -/
def Explanation (labels : Labels) (v : Venue n) (wallet : Fin n) (decode : Decode)
    (ys : List (Payment n)) (a : Asset) (s : State n) (who : Signer)
    (xs : List (Step p n)) : Prop :=
  Mismatch labels v wallet decode ys (calls xs) ∨
  Reuse (p.sha who.key) (charges a wallet s xs) ∨
  ∃ c ∈ charges a wallet s xs, ∃ prior x,
    Posted a wallet s xs prior x c ∧ Alternative who prior c.request

theorem over {book : List Request} (away : wallet ≠ v.treasury)
    (same : (calls xs).map Call.inv = ys.map (call labels v))
    (timed : Timed who xs) (all : released who.key xs ⊆ book)
    (drop : (ledger s xs).balance a wallet + (book.map (limit v a decode)).sum <
      s.balance a wallet) :
    Explanation labels v wallet decode ys a s who xs := by
  by_cases bad : Mismatch labels v wallet decode ys (calls xs)
  · exact .inl bad
  have ok := covered (a := a) away same bad
  have zero : amount false true a wallet (journal s xs) = 0 := untagged ok
  have loss : SignedBudget.Excess a wallet s xs (limit v a decode) book := by
    unfold SignedBudget.Excess
    rw [zero,Nat.add_zero]
    exact drop
  right
  rcases SignedBudget.excess timed all loss with dup | ⟨c,mem,l,x,posted,high⟩
  · exact .inl dup
  refine .inr ⟨c,mem,l,x,posted,high.resolve_left ?_⟩
  obtain ⟨r,_,eq,tag,_,value,_⟩ := posted
  have seen : x ∈ calls xs := by simp [eq,calls]
  rw [value]
  exact Nat.not_lt_of_ge ((ok x seen).2 _ tag)

/-- A loss without any HTTP signing or key exposure by the selected
    signer identifies a specific untagged deposit in the affected asset.
    Other keys, passwords and detached signatures are unrestricted.
    No decoder or replay policy is used here. -/
theorem quiet {entries : List Entry} (pass : AssetAccess.approved entries)
    (binding : FarmJournal.Bound entries labels) (away : wallet ≠ v.treasury)
    (same : (calls xs).map Call.inv = ys.map (call labels v))
    (timed : Timed who xs)
    (safe : .exposeKey who.key ∉ TimedHistory.events xs)
    (silent : ∀ event, .send who.key event ∉ TimedHistory.events xs)
    (loss : (ledger s xs).balance a wallet < s.balance a wallet) :
    ∃ x ∈ calls xs, ∃ y ∈ ys,
      x.inv = call labels v y ∧ x.tag = none ∧ y.caller = wallet ∧ 0 < y.amount ∧
      ((y.method = .stake ∧ v.principal = a) ∨ (y.method = .fund ∧ v.reward = a)) := by
  have mapped := FarmJournal.mapped binding v ys
  rw [← same] at mapped
  obtain ⟨front,inv,back,left,op,right,_,_,_,eq,ops,_,_,_,_,_,asset,positive⟩ :=
    AssetTrace.debit (s := s) pass mapped a wallet loss
  have here : inv ∈ (calls xs).map Call.inv := by rw [eq]; simp
  obtain ⟨x,seen,rfl⟩ := List.mem_map.mp here
  have absent : x.tag = none := by
    cases tag : x.tag with
    | none => rfl
    | some req =>
      have route := TimedHistory.tagged timed x seen req tag
      rcases (SignerTimeline.request (TimedHistory.events xs) who.key req).mp route.2.1 with
        exposed | ⟨event,sent,_⟩
      · exact False.elim (safe exposed)
      · exact False.elim (silent event sent)
  rw [same] at here
  obtain ⟨y,member,matchInv⟩ := List.mem_map.mp here
  have located : op ∈ x.inv.ops := by rw [ops]; simp
  rw [← matchInv] at located
  obtain rfl := List.mem_singleton.mp (show op ∈ [operation v y] from located)
  refine ⟨x,seen,y,member,matchInv.symm,absent,?_⟩
  cases method : y.method <;> simp [operation,method,Ledger.debit,away] at positive asset ⊢
  all_goals
    by_cases eq : wallet = y.caller
    · exact ⟨eq.symm,by simpa [eq] using positive,asset⟩
    · simp [eq] at positive

/-- The host retains the payment order and attaches requests and
    observations. The farm model determines every operation and grant. -/
def Bound (entries : List Entry) (labels : Labels) (v : Venue n)
    (s : State n) (final : FarmCalls.Snapshot n) : Prop :=
  ∀ {p : Population} (who : Signer) (xs : List (Step p n)),
    (calls xs).map Call.inv = final.payments.map (call labels v) → Timed who xs →
    ledger s xs = final.ledger ∧ TimedHistory.Recorded entries who s xs ∧
    ∀ wallet, wallet ≠ v.treasury → ∀ a decode book, released who.key xs ⊆ book →
      final.ledger.balance a wallet + (book.map (limit v a decode)).sum < s.balance a wallet →
      Explanation labels v wallet decode final.payments a s who xs

def Checked (entries : List Entry) : Prop :=
  ∃ labels, FarmJournal.Bound entries labels ∧
    ∀ {n : Nat} (v : Venue n) (s : State n) (height : Nat) (requests : List (FarmCalls.Request n)),
      Bound entries labels v s (FarmCalls.run v (FarmCalls.initial s height) requests)

theorem checked {entries : List Entry} (pass : AssetAccess.approved entries)
    (roots : FarmJournal.Roots (AssetAccess.origins entries .transfer)) :
    Checked entries := by
  obtain ⟨lab,binding,all⟩ := FarmCalls.checked pass roots
  refine ⟨lab,binding,?_⟩
  intro n v s height requests p who xs same timed
  have report := (all v s height requests).journal
  have eq := report.ledger
  have mapped := report.mapped
  rw [← same] at eq mapped
  refine ⟨eq,(TimedHistory.checked pass who s xs mapped timed).2.1,?_⟩
  intro wallet away a decode book supplied loss
  rw [← eq] at loss
  exact over away same timed supplied loss

end SoraSwap.FarmBudget

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MultiSigner

/-!
Account for a set of credentials on one ledger. Split out the outflows
of every selected key exactly once, leaving only the untagged outflows
and those of keys outside the set. All credits are retained, even when
they mask a loss in the closing balance.
-/

namespace SoraSwap.JointBudget

open MultiSigner (Directory Row Step ledger journal project signer)
open SignerTimeline (Population)
open CanonicalRequest (Request)
open Ledger (Asset State)
open SignedBudget (Charge charges released)
open SignedHistory (amount movement)

variable {n : Nat} {p : Population}

def assigned (keys : List Nat) (row : Row n) : Bool :=
  match row.tag with
  | none => false
  | some (k,_) => decide (k ∈ keys)

def outside (keys : List Nat) (a : Asset) (i : Fin n) (log : List (Row n)) :=
  (log.map fun row =>
    if assigned keys row then 0 else movement true a i (row.project 0)).sum

def incoming (a : Asset) (i : Fin n) (log : List (Row n)) :=
  (log.map fun row => movement false a i (row.project 0)).sum

def spend (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n)) (k : Nat) :=
  ((charges a i s (project k xs)).map Charge.value).sum

/-- Forgetting the tag cannot change the value of an instruction. -/
private theorem partition (out : Bool) (a : Asset) (i : Fin n) (log : List (Row n)) :
    amount true out a i (log.map (Row.project 0)) +
    amount false out a i (log.map (Row.project 0)) =
    (log.map fun row => movement out a i (row.project 0)).sum := by
  induction log with
  | nil => rfl
  | cons row log ih =>
    simp only [amount,List.map_cons,List.sum_cons] at ih ⊢
    cases (row.project 0).tag <;> simp at ih ⊢ <;> omega

private theorem remove_key {k : Nat} {keys : List Nat} (newKey : k ∉ keys)
    (a : Asset) (i : Fin n) (log : List (Row n)) :
    outside keys a i log =
      amount true true a i (log.map (Row.project k)) + outside (k :: keys) a i log := by
  induction log with
  | nil => rfl
  | cons row log ih =>
    simp only [outside,amount,List.map_cons,List.sum_cons] at ih ⊢
    rcases row with ⟨_ | ⟨id,req⟩,entry,op⟩
    · simp [assigned,Row.project,MultiSigner.select] at ih ⊢
      omega
    · by_cases same : id = k
      · subst id
        simp [assigned,Row.project,MultiSigner.select,newKey,movement] at ih ⊢
        omega
      · simp [assigned,Row.project,MultiSigner.select,same] at ih ⊢
        omega

/-- Exact conservation for every distinct list of keys, asset and account. -/
theorem balance (keys : List Nat) (unique : keys.Nodup)
    (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n)) :
    (ledger s xs).balance a i + (keys.map (spend a i s xs)).sum +
        outside keys a i (journal s xs) =
      s.balance a i + incoming a i (journal s xs) := by
  induction keys with
  | nil =>
    have flow := SignedBudget.balance a i s (project 0 xs)
    rw [SignedBudget.charges,SignedBudget.total,← TimedHistory.journal,
      MultiSigner.state,MultiSigner.rows,Nat.add_assoc,Nat.add_assoc (s.balance a i),partition false,
      partition true] at flow
    have empty (row : Row n) : assigned [] row = false := by
      cases h : row.tag <;> simp [assigned,h]
    simp [outside,empty,incoming] at flow ⊢
    exact flow
  | cons k keys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have previous := ih rest
    rw [remove_key fresh,← MultiSigner.rows] at previous
    simp only [List.map_cons,List.sum_cons,spend,SignedBudget.charges,
      SignedBudget.total,TimedHistory.journal] at previous ⊢
    omega

abbrev Limits := Nat → Request → Nat
abbrev Books := Nat → List Request

def allowance (limit : Limits) (book : Books) (k : Nat) :=
  ((book k).map (limit k)).sum

/-- An exception is located at a particular selected key. The alternative
    signing route is observed at the actual prefix of a charged call. -/
def ExceptionFor (users : Directory) (a : Asset) (i : Fin n) (s : State n)
    (xs : List (Step p n)) (limit : Limits) (k : Nat) : Prop :=
  SignedBudget.Reuse (p.sha k) (charges a i s (project k xs)) ∨
    ∃ c ∈ charges a i s (project k xs), ∃ l, MultiSigner.Charged k a i s xs l c ∧
      (limit k c.request.val < c.value ∨
        SignedBudget.Alternative (signer users k) (project k l) c.request)

variable {keys : List Nat} {users : Directory} {a : Asset} {i : Fin n}
  {s : State n} {xs : List (Step p n)} {limit : Limits} {book : Books}

theorem capped (valid : MultiSigner.Timed users xs)
    (all : ∀ k ∈ keys, released k (project k xs) ⊆ book k)
    (clean : ∀ k ∈ keys, ¬ ExceptionFor users a i s xs limit k) :
    (keys.map (spend a i s xs)).sum ≤ (keys.map (allowance limit book)).sum := by
  have one (k : Nat) (mem : k ∈ keys) :
      spend a i s xs k ≤ allowance limit book k := by
    apply SignedBudget.cap (MultiSigner.timed_iff.mp valid k) (all k mem)
    rintro (reuse | ⟨c,seen,prior,y,posted,reason⟩)
    · exact clean k mem (.inl reuse)
    · obtain ⟨l,rfl,actual⟩ := MultiSigner.charged posted
      exact clean k mem (.inr ⟨c,seen,l,actual,reason⟩)
  clear all clean
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k keys ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (one k List.mem_cons_self)
      (ih (fun key h => one key (List.mem_cons_of_mem _ h)))

/-- Compare original balance plus all incoming value with closing balance,
    debits outside the selected set, and a separate book for each key. -/
def Excess (keys : List Nat) (a : Asset) (i : Fin n) (s : State n)
    (xs : List (Step p n)) (limit : Limits) (book : Books) : Prop :=
  (ledger s xs).balance a i + outside keys a i (journal s xs) +
    (keys.map (allowance limit book)).sum < s.balance a i + incoming a i (journal s xs)

theorem excess (unique : keys.Nodup) (valid : MultiSigner.Timed users xs)
    (all : ∀ k ∈ keys, released k (project k xs) ⊆ book k)
    (drop : Excess keys a i s xs limit book) :
    ∃ k ∈ keys, ExceptionFor users a i s xs limit k := by
  apply Classical.byContradiction
  intro no
  have bound := capped (a := a) (i := i) (s := s) (limit := limit) valid all
    (fun k mem h => no ⟨k,mem,h⟩)
  have eq := balance keys unique a i s xs
  unfold Excess at drop
  omega

def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : State n) (xs : List (Step p n)),
    AssetTrace.Mapped entries (MultiSigner.invocations xs) → MultiSigner.Timed users xs →
    MultiSigner.Recorded entries users s xs ∧
    ∀ keys : List Nat, keys.Nodup → ∀ a i limit book,
      (∀ k ∈ keys, released k (project k xs) ⊆ book k) → Excess keys a i s xs limit book →
      ∃ k ∈ keys, ExceptionFor users a i s xs limit k

theorem checked {entries : List AssetAccess.Entry} (pass : AssetAccess.approved entries) :
    Checked entries := by
  intro n p users s xs mapped valid
  exact ⟨MultiSigner.recorded pass mapped valid,fun _ unique _ _ _ _ => excess unique valid⟩

end SoraSwap.JointBudget

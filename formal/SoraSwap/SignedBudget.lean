/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TimedHistory

/-!
For each account and asset, compare all successful tagged outgoing principal
to a function of the actual browser requests. Repeated instructions in one
batch share one limit. A refusal consumes nothing. The limit is supplied by
the application, which must interpret the signed request in ledger units.
-/
namespace SoraSwap.SignedBudget

open TimedHistory (Signer Step calls events journal ledger Timed)
open SignerTimeline (Population Event)
open SignedHistory (Call Row amount)
open CanonicalRequest (Accepted Request signed)
open Ledger (Asset State)

variable {n : Nat} {p : Population}

structure Charge where
  request : Accepted
  value : Nat

def gross (a : Asset) (i : Fin n) (x : Call n) :=
  amount true true a i (x.inv.ops.map (Row.mk x.tag x.inv.entry))

/-- One item per successful signed call with positive outgoing value. -/
def collect (a : Asset) (i : Fin n) (s : State n) : List (Call n) → List Charge
  | [] => []
  | x :: xs =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => collect a i s xs
    | some t =>
      let tail := collect a i t xs
      match x.tag with
      | none => tail
      | some req => if gross a i x = 0 then tail else ⟨req,gross a i x⟩ :: tail

def charges (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n)) :=
  collect a i s (calls xs)

def released (k : Nat) (xs : List (Step p n)) : List Request :=
  (events xs).filterMap fun e =>
    match SignerTimeline.sent k e with
    | some (.browser d) => some d.sent.req
    | _ => none

variable {a : Asset} {i : Fin n} {s : State n} {xs : List (Step p n)}
  {who : Signer} {c : Charge} {limit : Request → Nat}

private theorem add (first rest : List (Row n)) :
    amount true true a i (first ++ rest) =
    amount true true a i first + amount true true a i rest := by
  simp [amount,List.sum_append]

theorem total (ys : List (Call n)) :
    ((collect a i s ys).map Charge.value).sum =
    amount true true a i (SignedHistory.log s ys) := by
  induction ys generalizing s with
  | nil => rfl
  | cons x ys ih =>
    simp only [collect,SignedHistory.log]
    cases Ledger.run x.inv.auth s x.inv.ops with
    | none => exact ih
    | some t =>
      simp only [add]
      change _ = gross a i x + _
      cases tag : x.tag with
      | none =>
        have zero : gross a i x = 0 := by
          simp [gross,tag,amount,Function.comp_def]
          clear ih
          induction x.inv.ops <;> simp_all
        simp [zero,ih]
      | some req =>
        by_cases zero : gross a i x = 0 <;> simp [zero,ih]

theorem balance (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n)) :
    (ledger s xs).balance a i + ((charges a i s xs).map Charge.value).sum +
      amount false true a i (journal s xs) =
    s.balance a i + amount true false a i (journal s xs) +
      amount false false a i (journal s xs) := by
  rw [charges,total]
  exact SignedHistory.balances _ _ _ _

/-- The actual batch and its precise starting state can be recovered. -/
def Posted (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n))
    (prior : List (Step p n)) (x : Call n) (c : Charge) : Prop :=
  ∃ later t, xs = prior ++ .invoke x :: later ∧ x.tag = some c.request ∧
    Ledger.run x.inv.auth (ledger s prior) x.inv.ops = some t ∧
    c.value = gross a i x ∧ 0 < c.value

theorem locate (mem : c ∈ charges a i s xs) :
    ∃ prior x, Posted a i s xs prior x c := by
  induction xs generalizing s with
  | nil => cases mem
  | cons step xs ih =>
    cases step with
    | observe e =>
      obtain ⟨l,x,r,t,eq,ok⟩ := ih mem
      exact ⟨.observe e :: l,x,r,t,by rw [eq]; rfl,ok⟩
    | invoke y =>
      have later (h : c ∈ charges a i (Ledger.commit y.inv.auth s y.inv.ops) xs) :
          ∃ prior x, Posted a i s (.invoke y :: xs) prior x c := by
        obtain ⟨l,x,r,t,eq,ok⟩ := ih h
        exact ⟨.invoke y :: l,x,r,t,by rw [eq]; rfl,ok⟩
      change c ∈ collect a i s (y :: calls xs) at mem
      rw [collect] at mem
      cases run : Ledger.run y.inv.auth s y.inv.ops with
      | none =>
        apply later
        rw [run] at mem
        rw [Ledger.commit,run]
        exact mem
      | some t =>
        rw [run] at mem
        rw [Ledger.commit,run] at later
        cases tag : y.tag with
        | none => rw [tag] at mem; exact later mem
        | some req =>
          rw [tag] at mem
          by_cases zero : gross a i y = 0
          · simp only [zero,ite_true] at mem
            exact later mem
          · simp only [ite_eq_right zero,List.mem_cons] at mem
            rcases mem with rfl | h
            · exact ⟨[],y,xs,t,rfl,tag,run,rfl,Nat.pos_of_ne_zero zero⟩
            · exact later h

/-- The two charges must be different occurrences, even if all their
    fields are equal. Failed calls and zero debits cannot be witnesses. -/
def Reuse (sha : CanonicalRequest.Bytes → CanonicalRequest.Bytes) (cs : List Charge) : Prop :=
  ∃ front c middle d back, cs = front ++ c :: middle ++ d :: back ∧
    signed sha c.request.val = signed sha d.request.val

/-- Remove one matching request for each charge. Distinct signing messages
    ensure the removed request cannot be needed again. -/
theorem cover (sha : CanonicalRequest.Bytes → CanonicalRequest.Bytes)
    (cs : List Charge) (book : List Request)
    (unique : ¬ Reuse sha cs)
    (ok : ∀ c ∈ cs, c.request.val ∈ book ∧ c.value ≤ limit c.request.val) :
    (cs.map Charge.value).sum ≤ (book.map limit).sum := by
  induction cs generalizing book with
  | nil => exact Nat.zero_le _
  | cons c rest ih =>
    obtain ⟨mem,le⟩ := ok c List.mem_cons_self
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    have tail : ¬ Reuse sha rest := by
      rintro ⟨front,x,middle,y,back,eq,same⟩
      exact unique ⟨c :: front,x,middle,y,back,by rw [eq]; rfl,same⟩
    have smaller := ih (l ++ r) tail (by
      intro d seen
      obtain ⟨belongs,small⟩ := ok d (List.mem_cons_of_mem _ seen)
      refine ⟨?_, small⟩
      simp only [List.mem_append,List.mem_cons] at belongs ⊢
      rcases belongs with h | eq | h
      · exact .inl h
      · obtain ⟨middle,back,rfl⟩ := List.append_of_mem seen
        exact False.elim (unique ⟨[],c,middle,d,back,rfl,congrArg (signed sha) eq.symm⟩)
      · exact .inr h)
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at smaller ⊢
    omega

/-- At the time of this debit, the first cause differs from an exact browser
    release. A collision can involve another browser request. -/
def Alternative (who : Signer) (prior : List (Step p n)) (req : Accepted) : Prop :=
  ∃ l e r sig, events prior = l ++ e :: r ∧
    p.fields who.key req.val.body "signature_b64" = some sig ∧
    (e = .exposeKey who.key ∨
      (∃ event, e = .send who.key event ∧
        signed (p.sha who.key) req.val = signed (p.sha who.key) event.project.req ∧
        req.val.body ≠ event.project.req.body ∧
        p.sha who.key req.val.body = p.sha who.key event.project.req.body) ∨
      (∃ other, e = .send who.key (.other (.call other)) ∧ req.val = other.req ∧
        other.Evidence sig)) ∧
    ∀ j, SignerTimeline.Before (events prior) j
      (.signature who.key (signed (p.sha who.key) req.val)) ↔ l.length < j

theorem explain {prior : List (Step p n)} {x : Call n}
    (timed : Timed who xs) (posted : Posted a i s xs prior x c) :
    Alternative who prior c.request ∨ c.request.val ∈ released who.key xs := by
  obtain ⟨rest,_,split,tag,_⟩ := posted
  obtain ⟨path,known,sig,_,_,_,attached,_⟩ := timed prior x rest split c.request tag
  have available : SignerTimeline.Before (events prior) (events prior).length
      (.signature who.key (signed (p.sha who.key) c.request.val)) := by
    rw [SignerTimeline.Before,List.take_length]
    exact known
  obtain ⟨l,e,r,eq,_,cause,threshold⟩ :=
    SignerTimeline.origin c.request sig path attached available
  rcases cause with key | collision | other | ⟨d,rfl,same,_⟩
  · exact .inl ⟨l,e,r,sig,eq,attached,.inl key,threshold⟩
  · exact .inl ⟨l,e,r,sig,eq,attached,.inr (.inl collision),threshold⟩
  · exact .inl ⟨l,e,r,sig,eq,attached,.inr (.inr other),threshold⟩
  · right
    have obs : events xs = events prior ++ events rest := by simp [split,events]
    apply List.mem_filterMap.mpr
    refine ⟨.send who.key (.browser d), by rw [obs,eq]; simp, ?_⟩
    simp [SignerTimeline.sent,same]

/-- Loss beyond all untagged outflows and the supplied request limits. -/
def Excess (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n))
    (limit : Request → Nat) (book : List Request) : Prop :=
  (ledger s xs).balance a i + amount false true a i (journal s xs) +
    (book.map limit).sum < s.balance a i

def ExceptionAt (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n))
    (who : Signer) (limit : Request → Nat) : Prop :=
  Reuse (p.sha who.key) (charges a i s xs) ∨
  ∃ c ∈ charges a i s xs, ∃ prior x,
    Posted a i s xs prior x c ∧
      (limit c.request.val < c.value ∨ Alternative who prior c.request)

/-- A bound on the debits themselves, independent of deposits and
    other callers. This also applies when several keys share an account. -/
theorem cap {book : List Request} (timed : Timed who xs)
    (all : released who.key xs ⊆ book) (clean : ¬ ExceptionAt a i s xs who limit) :
    ((charges a i s xs).map Charge.value).sum ≤ (book.map limit).sum := by
  have unique : ¬ Reuse (p.sha who.key) (charges a i s xs) :=
    fun h => clean (.inl h)
  exact cover (limit := limit) _ _ book unique (by
    intro c mem
    obtain ⟨prior,x,ok⟩ := locate mem
    have no : ¬(limit c.request.val < c.value ∨ Alternative who prior c.request) :=
      fun bad => clean (.inr ⟨c,mem,prior,x,ok,bad⟩)
    exact ⟨all ((explain timed ok).resolve_left (fun h => no (.inr h))),
      Nat.le_of_not_lt (fun h => no (.inl h))⟩)

/-- The book can contain each released browser request just once. An
    application may also use all releases, which gives a weaker bound.
    There is no global no-compromise, no-collision or no-replay premise. -/
theorem excess {book : List Request} (timed : Timed who xs)
    (all : released who.key xs ⊆ book) (drop : Excess a i s xs limit book) :
    ExceptionAt a i s xs who limit := by
  apply Classical.byContradiction
  intro clean
  have capped := cap timed all clean
  have eq := balance a i s xs
  unfold Excess at drop
  omega

/-- Combine the numerical bound with the position and attribution of
    every posted row under the actual asset plan. -/
def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n p} (who : Signer) (s : State n) (xs : List (Step p n)),
    AssetTrace.Mapped entries ((calls xs).map Call.inv) → Timed who xs →
    TimedHistory.Recorded entries who s xs ∧
    ∀ a i limit book, released who.key xs ⊆ book → Excess a i s xs limit book →
      ExceptionAt a i s xs who limit

theorem checked {entries : List AssetAccess.Entry} (pass : AssetAccess.approved entries) :
    Checked entries := by
  intro n p who s xs mapped timed
  exact ⟨(TimedHistory.checked pass who s xs mapped timed).2.1,
    fun _ _ _ _ => excess timed⟩

end SoraSwap.SignedBudget

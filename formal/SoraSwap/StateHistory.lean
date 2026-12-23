/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateReading
import SoraSwap.PostedHistory

/-! Align one private point journal with each committed call, including
    calls with no payments. Concatenate exactly once to carry the overlay across calls. -/
namespace SoraSwap.StateHistory
open StateReading (Frame Query)
open StateJournal (Image Event Valid)
open StateCell (Codec)
open PostedHistory (Batch Policy)
open AssetIntent (Ticket)

abbrev Actual := Ticket × List (Option Event)

def evidence (f : Frame) : Actual := (f.ticket,f.events.map some)

def same : List Frame → List Actual → Bool
  | [],[] => true
  | f :: fs,(t,ops) :: more =>
    decide (t = f.ticket) && StateCompare.complete f.events ops && same fs more
  | _,_ => false

def journal (fs : List Frame) := fs.flatMap Frame.events

structure Anchor where
  root : StateRoot.Word
  actual : List Actual

def accepts (a : Anchor) (ps : List StatePoint.Proof) (fs : List Frame) :=
  same fs a.actual && StateJournal.accepts a.root ps (journal fs)

/-- A successful call can write durable state without posting an asset
    operation. Retain its effects between payment calls. -/
def batches {n : Nat} (s : Ledger.State n) : List (SignerAudit.Input n) → List (Batch n)
  | [] => []
  | .invoke x :: rest =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => batches s rest
    | some t => PostedHistory.batch x :: batches t rest
  | _ :: rest => batches s rest

def committed {n : Nat} {p : SignerTimeline.Population} (s : Ledger.State n)
    (xs : List (MultiSigner.Step p n)) := batches s (SignerAudit.inputs xs)

theorem state_only {n : Nat} (s : Ledger.State n) (x : MultiSigner.Call n)
    (rest : List (SignerAudit.Input n)) (empty : x.inv.ops = []) :
    batches s (.invoke x :: rest) = PostedHistory.batch x :: batches s rest := by
  rw [batches,empty]
  rfl

theorem principal {n : Nat} (s : Ledger.State n) (inputs : List (SignerAudit.Input n)) :
    (batches s inputs).filter (fun b => !b.ops.isEmpty) =
      (EffectAudit.batches s inputs).map PostedHistory.batch := by
  induction inputs generalizing s with
  | nil => rfl
  | cons e more ih =>
    cases e with
    | invoke x =>
      rw [batches,EffectAudit.batches]
      cases Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        cases h : x.inv.ops.isEmpty <;> simp [PostedHistory.batch,h,ih]
    | _ => exact ih s

theorem ordered {n : Nat} {p : SignerTimeline.Population} (s : Ledger.State n)
    (xs : List (MultiSigner.Step p n)) :
    (committed s xs).filter (fun b => !b.ops.isEmpty) = PostedHistory.posted s xs :=
  principal s _

def quiet {n : Nat} (d : Policy n) (f : Frame) (b : Batch n) :=
  f.selectors.isEmpty && decide (b.name = f.ticket.root ∧
    b.tag = some (f.ticket.key,f.ticket.request)) &&
    f.ticket.check d.network d.users [f.ticket.signature]

def bind {n : Nat} (c : Codec) (d : Policy n) (f : Frame) (b : Batch n) :=
  StateReading.ready c f && decide (StateCompare.payments f.events = b.ops.length) &&
    if b.ops.isEmpty then quiet d f b else
      (PostedHistory.lookup d b).any fun app => decide (app.ticket = f.ticket)

def pairs {n : Nat} (c : Codec) (d : Policy n) : List Frame → List (Batch n) → Bool
  | [],[] => true
  | f :: fs,b :: bs => bind c d f b && pairs c d fs bs
  | _,_ => false

def aligned {n : Nat} (c : Codec) (d : Policy n) (fs : List Frame) (bs : List (Batch n)) :=
  decide (fs.map Frame.ticket).Nodup && pairs c d fs bs

variable {n : Nat} {c : Codec} {d : Policy n} {fs : List Frame} {bs : List (Batch n)}
  {f : Frame} {b : Batch n} {a : Anchor} {actual : List Actual} {s : Image}
  {db : StatePoint.Store} {ps : List StatePoint.Proof} {before after : List Event}

theorem same_iff : same fs actual = true ↔ actual = fs.map evidence := by
  induction fs generalizing actual with
  | nil => cases actual <;> simp [same]
  | cons f fs ih =>
    cases actual with
    | nil => simp [same]
    | cons x xs =>
      obtain ⟨t,ops⟩ := x
      simp [same,StateCompare.exact,ih,evidence,and_assoc]

theorem sound (root : a.root = StatePoint.commitment db) (fits : StatePoint.size db < 2^64)
    (safe : ¬ StateJournal.ConflictAt db ps) (yes : accepts a ps fs = true) :
    a.actual = fs.map evidence ∧ Valid (StatePoint.read db) (journal fs) ∧
      ps.map StatePoint.Proof.path = StateJournal.needed (journal fs) := by
  obtain ⟨ok,pass⟩ := Bool.and_eq_true_iff.mp yes
  rw [root] at pass
  exact ⟨same_iff.mp ok,(StateJournal.sound fits pass safe).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1⟩

theorem paired (pass : pairs c d fs bs = true) :
    fs.length = bs.length ∧ ∀ (i : Nat) f, fs[i]? = some f →
      ∃ b, bs[i]? = some b ∧ StateReading.ready c f = true ∧
        StateCompare.payments f.events = b.ops.length ∧
        (b.ops = [] → quiet d f b = true) ∧
        (b.ops ≠ [] → ∃ app, PostedHistory.Approved d b app ∧ app.ticket = f.ticket) := by
  induction fs generalizing bs with
  | nil => cases bs <;> simp_all [pairs]
  | cons f fs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨hit,more⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨len,each⟩ := ih more
      refine ⟨by simp [len],?_⟩
      intro i x atIndex
      cases i with
      | zero =>
        cases atIndex
        obtain ⟨both,approved⟩ := Bool.and_eq_true_iff.mp hit
        obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp both
        refine ⟨b,rfl,ok,of_decide_eq_true len,?_,?_⟩
        · intro empty
          simpa only [empty,List.isEmpty_nil,ite_true] using approved
        · intro nonempty
          rw [ite_eq_right (by simpa using nonempty)] at approved
          obtain ⟨app,h,k⟩ := (Option.any_eq_true _ _).mp approved
          exact ⟨app,PostedHistory.lookup_iff.mp h,of_decide_eq_true k⟩
      | succ i => exact each i x atIndex

theorem portion (ok : Valid s (before ++ after)) : Valid (before.foldl StateJournal.apply s) after := by
  intro l e r cut
  have h := ok (before ++ l) e r (by rw [cut,List.append_assoc])
  rwa [List.foldl_append] at h

theorem head (ok : Valid s (before ++ after)) : Valid s before := by
  intro l e r cut
  exact ok l e (r ++ after) (by simp [cut])

theorem origin {t : Ticket} {addr : String} {q : Query} {v : Option AssetValues.Value}
    (valid : Valid s (journal fs)) (hit : StateReading.read c fs t addr q = some v) :
    ∃ left f right, fs = left ++ f :: right ∧ f.ticket = t ∧ t.address = addr ∧
      ∃ a ∈ f.selectors, a.query = q ∧
        StateReading.Origin c t ((journal left).foldl StateJournal.apply s) f.events q a.event v := by
  obtain ⟨f,mem,ticket,address,a,yes,qry,ok⟩ := StateReading.selected hit
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  have split : journal fs = journal l ++ (f.events ++ journal r) := by simp [journal,eq]
  rw [split] at valid
  exact ⟨l,f,r,eq,ticket,address,a,yes,qry,StateReading.origin (head (portion valid)) ok⟩

end SoraSwap.StateHistory

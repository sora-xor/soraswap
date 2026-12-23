/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestIsolation
import SoraSwap.CodeC10GuestLedger

/-! Vary the host's private pointer table at each service and the hidden
part of the ledger at the same time as stale guest memory. Describe the
permitted observations before interpreting or admitting any request. -/
namespace SoraSwap.CodeC10GuestConfidentiality
open CodeC10GuestQueue (Window Settings reads send replay)
open CodeC10GuestLedger (Receipt settle commit)
open CodeC10GuestJournal (windows)
open CodeC10GuestTree (Closed Principal)
open CodeC10GuestIsolation (Same Children)
open CodeC10HostQueue (State Pricing Origin stamp)
open CodeC10HostFrame (Decoder Request Bank decode visible)
open CodeC10Queue (Catalog)
open Ledger (Admit)
open LedgerLocality (View Agree Covers)

variable {n : Nat}

def slots (id : Nat) : List Nat :=
  if id == 0x22 || id == 0x23 then [10,11,12] else [10,11,12,13,14]

-- The registration flags are immediates. A null scope does not dereference
-- a pointer. An unsupported service does not resolve any pointers.
def handles (id : Nat) (b : Bank) : List Nat :=
  match id with
  | 0x20 => [10,11,14]
  | 0x22 | 0x23 => [10,11,12]
  | 0x2c => if b 14 = 0 then [10,11,12,13] else [10,11,12,13,14]
  | _ => []

structure Access (w : Window) (x y : Settings n) : Prop where
  permissions : ∀ i ∈ slots w.id, x.decoder.readable i = y.decoder.readable i
  values : ∀ i ∈ handles w.id w.regs, x.decoder.read (w.regs i) = y.decoder.read (w.regs i)
  authority : stamp x.origin = stamp y.origin

variable {w : Window} {x y : Settings n} {ws : List Window} {xs ys : List (Settings n)}
  {q : State n} {fees : Pricing n} {query : Option Catalog}

theorem allowed (same : Access w x y) : visible x.decoder w.id = visible y.decoder w.id := by
  have h := same.permissions
  unfold slots at h
  unfold visible
  split at h <;> rename_i eq <;>
    simp only [eq, Bool.true_or, Bool.and_true, Bool.false_or,
      h 10 (by simp),h 11 (by simp),h 12 (by simp)]
  rw [h 13 (by simp),h 14 (by simp)]

theorem interpreted (same : Access w x y) :
    decode x.decoder w.id w.regs = decode y.decoder w.id w.regs := by
  have h := same.values
  simp only [decode,allowed same]
  split <;> rename_i id <;> try rfl
  · rw [id] at h
    simp only [Decoder.asset,Decoder.registration,h 10 (by simp [handles]),
      h 11 (by simp [handles]),h 14 (by simp [handles])]
  · rw [id] at h
    simp only [Decoder.asset,Decoder.account,Decoder.amount,h 10 (by simp [handles]),
      h 11 (by simp [handles]),h 12 (by simp [handles])]
  · rw [id] at h
    simp only [Decoder.asset,Decoder.account,Decoder.amount,h 10 (by simp [handles]),
      h 11 (by simp [handles]),h 12 (by simp [handles])]
  · rw [id,handles] at h
    by_cases eq : w.regs 14 = 0
    · rw [ite_eq_left eq] at h
      simp only [Decoder.account,Decoder.asset,Decoder.amount,Decoder.space,eq,↓reduceIte,
        h 10 (by simp),h 11 (by simp),h 12 (by simp),h 13 (by simp)]
    · rw [ite_eq_right eq] at h
      simp only [Decoder.account,Decoder.asset,Decoder.amount,Decoder.space,
        h 10 (by simp),h 11 (by simp),h 12 (by simp),h 13 (by simp),h 14 (by simp)]

inductive Paired : List Window → List (Settings n) → List (Settings n) → Prop where
  | done : Paired [] [] []
  | missing {w : Window} {ws : List Window} : Paired (w::ws) [] []
  | extra {x y : Settings n} {xs ys : List (Settings n)} : Paired [] (x::xs) (y::ys)
  | cons {w : Window} {ws : List Window} {x y : Settings n} {xs ys : List (Settings n)} : Access w x y → Paired ws xs ys →
      Paired (w::ws) (x::xs) (y::ys)

theorem sent (same : Access w x y) :
    send query fees q w x = send query fees q w y := by
  simp only [send,interpreted same,CodeC10HostQueue.enqueue,CodeC10HostQueue.record,same.authority]

theorem paired (same : Paired ws xs ys) :
    reads ws xs = reads ws ys ∧ replay query fees q ws xs = replay query fees q ws ys := by
  induction same generalizing q with
  | done | missing | extra => exact ⟨rfl,rfl⟩
  | cons eq _ ih =>
    constructor
    · simp only [reads,interpreted eq,(@ih q).1]
    · simp only [replay,sent eq,fun u => (@ih u).2]

-- The observation contains all visible postings and charges. It records
-- rejection without exposing a ledger snapshot.
def publicResult (r : Option (Receipt n)) :=
  r.map fun a => (a.queued,a.charges,a.requests)

variable {v : View n} {s t : Ledger.State n} {auth other : Admit n}

def Covered (v : View n) (auth other : Admit n) (ws : List Window) (xs : List (Settings n)) :=
  ∀ rs, reads ws xs = some rs → Covers v auth other (rs.map Request.op)

def Equivalent (v : View n) (q : State n) (s t : Ledger.State n)
    (l r : Option (Receipt n)) :=
  publicResult l = publicResult r ∧
    (commit q s l).1 = (commit q t r).1 ∧
    Agree v (commit q s l).2 (commit q t r).2

theorem privateState (agree : Agree v s t) (same : Paired ws xs ys)
    (covers : Covered v auth other ws xs) :
    Equivalent v q s t (settle query fees auth q s ws xs) (settle query fees other q t ws ys) := by
  obtain ⟨read,post⟩ := paired (query := query) (fees := fees) (q := q) same
  simp only [settle,← read,← post,Option.bind_eq_bind]
  cases h : reads ws xs with
  | none => exact ⟨rfl,rfl,agree⟩
  | some rs =>
    have related := LedgerLocality.batch agree (covers rs h)
    simp only [Option.bind_some]
    cases gate : (guard (CodeC10GuestDirect.global rs) : Option Unit) with
    | none => exact ⟨rfl,rfl,agree⟩
    | some _ =>
      cases p : replay query fees q ws xs with
      | none => exact ⟨rfl,rfl,agree⟩
      | some z =>
        obtain ⟨l,gas⟩ := z
        simp only [Option.bind_some]
        cases left : Ledger.run auth s (rs.map Request.op) <;>
          cases right : Ledger.run other t (rs.map Request.op) <;>
          rw [left,right] at related
        · exact ⟨rfl,rfl,agree⟩
        · contradiction
        · contradiction
        · exact ⟨rfl,rfl,related⟩

def Protected (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) :=
  ∀ {n : Nat} {j k children others ps} {xs ys : List (Settings n)}
    {v : View n} {s t : Ledger.State n} {auth other : Admit n},
    Same j k → Children children others → Closed files bundle table j children ps →
    Paired (windows ps) xs ys → Agree v s t → Covered v auth other (windows ps) xs →
    j.done = k.done ∧ Closed files bundle table k others ps ∧
      ∀ query fees q, replay query fees q (windows ps) xs = replay query fees q (windows ps) ys ∧
        Equivalent v q s t (settle query fees auth q s (windows ps) xs)
          (settle query fees other q t (windows ps) ys)

theorem protectedState (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) : Protected files bundle table := by
  intro n j k children others ps xs ys v s t auth other same rest tree access agree covered
  exact ⟨(CodeC10GuestIsolation.outputs same).1, CodeC10GuestIsolation.unchanged same rest tree,
    fun _ _ _ => ⟨(paired access).2,privateState agree access covered⟩⟩

end SoraSwap.CodeC10GuestConfidentiality

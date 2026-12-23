/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireCertificate
import SoraSwap.AttemptRollback

namespace EarlierSend
open SoraSwap
open Ledger (State)
open MultiSigner (Call Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open CanonicalRequest (Request Accepted)
open WireList (Capture capture)
open PostingWindow (collect)
open AttemptRollback (Same)
set_option Elab.async false

variable {n : Nat} {p : Population} {s t : State n} {xs ys left right : List (Step p n)}
  {prior es : List (Event p)} {b : Batch n} {c : Call n} {j i k : Nat} {req : Accepted}
  {cap : Capture} {vs : List Capture} {ws : List (List (Event p) × Batch n)}

/-- Check the entire request as well as the recorded HTTP signature.
Only events strictly before the invocation are supplied to this test. -/
def compare (tag : Nat × Request) (cap : Capture) : Event p → Bool
  | .send i (.browser d) =>
    decide (tag = (i,d.sent.req)) && WireTrace.equal (capture d) cap
  | _ => false

def priorSend (es : List (Event p)) (b : Batch n) (cap : Capture) :=
  b.tag.any fun tag => es.any (compare tag cap)

theorem prior_iff (tag : b.tag = some (j,req.val)) :
    priorSend es b cap = true ↔
      ∃ d, Event.send j (.browser d) ∈ es ∧ req.val = d.sent.req ∧ capture d = cap := by
  simp only [priorSend,tag,Option.any_some,List.any_eq_true]
  constructor
  · rintro ⟨e,hit,ok⟩
    cases e with
    | send i ev =>
      cases ev with
      | browser d =>
        obtain ⟨eq,same⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨rfl,body⟩ := Prod.mk.inj (of_decide_eq_true eq)
        exact ⟨d,hit,body,WireTrace.equal_iff.mp same⟩
      | other => contradiction
    | _ => contradiction
  · rintro ⟨d,hit,body,rfl⟩
    exact ⟨_,hit,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Prod.ext rfl body),
      WireTrace.equal_iff.mpr rfl⟩⟩

def allBefore (ws : List (List (Event p) × Batch n)) (vs : List Capture) :=
  decide (ws.length = vs.length) &&
    (ws.zip vs).all fun x => priorSend x.1.1 x.1.2 x.2

def check (s : State n) (xs : List (Step p n)) (vs : List Capture) :=
  allBefore (collect s [] xs) vs

theorem tested :
    allBefore ws vs = true ↔ ws.length = vs.length ∧
      ∀ k : Nat, ∀ es b cap, ws[k]? = some (es,b) → vs[k]? = some cap →
        priorSend es b cap = true := by
  rw [allBefore,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro valid k es b cap pos slot
    exact valid ((es,b),cap) (List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.mpr ⟨pos,slot⟩))
  · intro valid
    rintro ⟨⟨es,b⟩,cap⟩ mem
    obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    exact valid k es b cap (List.getElem?_zip_eq_some.mp hit).1 (List.getElem?_zip_eq_some.mp hit).2

theorem atCall (ok : check s xs vs = true) (split : xs = left ++ .invoke c :: right)
    (ran : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) (tag : (batch c).tag = some (j,req.val))
    (slot : vs[(posted s left).length]? = some cap) :
    ∃ d, Event.send j (.browser d) ∈ events left ∧ req.val = d.sent.req ∧ capture d = cap := by
  exact (prior_iff tag).mp ((tested.mp ok).2 _ _ _ _ (PostingWindow.before split ran active) slot)

theorem earlierOnly (split : xs = left ++ .invoke c :: right)
    (ran : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) (tag : (batch c).tag = some (j,req.val))
    (slot : vs[(posted s left).length]? = some cap)
    (absent : ∀ d, Event.send j (.browser d) ∈ events left → req.val = d.sent.req → capture d ≠ cap) :
    check s xs vs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨d,seen,body,eq⟩ := atCall ok split ran active tag slot
  exact absent d seen body eq

theorem congruent (same : Same s xs ys) : check s xs vs = check s ys vs := by
  rw [check,check,same.timing]

theorem segment (checked : allBefore (collect s prior (xs ++ ys)) vs = true) :
    allBefore (collect s prior xs) (vs.take (posted s xs).length) = true ∧
    allBefore (collect (ledger s xs) (prior ++ events xs) ys)
      (vs.drop (posted s xs).length) = true := by
  rw [PostingWindow.append] at checked
  obtain ⟨len,each⟩ := tested.mp checked
  rw [List.length_append] at len
  rw [← PostingWindow.count s prior xs]
  constructor
  · refine tested.mpr ⟨by rw [List.length_take]; omega,?_⟩
    intro k es b cap pos slot
    have lt := (List.getElem?_eq_some_iff.mp pos).choose
    rw [List.getElem?_take,ite_eq_left lt] at slot
    exact each k es b cap ((List.getElem?_append_left lt).trans pos) slot
  · refine tested.mpr ⟨by rw [List.length_drop]; omega,?_⟩
    intro k es b cap pos slot
    rw [List.getElem?_drop] at slot
    apply each _ es b cap _ slot
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact pos

open Lean in
run_elab do
  for name in #[`EarlierSend.prior_iff,
      `EarlierSend.tested,
      `EarlierSend.atCall,
      `EarlierSend.earlierOnly,
      `EarlierSend.congruent,
      `EarlierSend.segment] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end EarlierSend

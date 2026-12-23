/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireLocation
import C10WireEffects
import C10WireTaira

namespace WireOperations
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged selected)
open MultiSigner (Step ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open NativeLegs (Cut)
open Ledger (Op)
open WireLocation (index)
open WireEffects (Effect)
open NativeScope (replayLedger)
open FundingLedger (book)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store}
  {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
  {rows : List Row} {s : Ledger.State n} {u : Iroha.Ledger} {left right : List Tagged}
  {k i x : Nat} {b : Batch n} {op : Op n} {l z : Iroha.Ledger} {t : Ledger.State n}

/-- Replay the policy and funding rules independently of the original host
permissions. The permissions come from the linked writer records. -/
structure Transition (s t : Ledger.State n) (op : Op n) : Prop where
  applied : Ledger.step (fun _ _ => true) s op = some t
  valid : Ledger.allowed s op.asset op.action = true
  policy : ∀ a, t.policy a =
    if a = op.asset then Ledger.nextPolicy (s.policy a) op.action else s.policy a
  frame : ∀ a, a ≠ op.asset →
    t.policy a = s.policy a ∧ t.supply a = s.supply a ∧ t.balance a = s.balance a
  balance : ∀ i, Ledger.debit i op.action ≤ s.balance op.asset i ∧
    t.balance op.asset i + Ledger.debit i op.action = s.balance op.asset i + Ledger.credit i op.action
  supply : t.supply op.asset + Ledger.destroyed op.action = s.supply op.asset + Ledger.issued op.action
  backed : Ledger.Backed s → Ledger.Backed t

theorem transition (run : Ledger.step (fun _ _ => true) s op = some t) : Transition s t op := by
  obtain ⟨_,balance,supply⟩ := Ledger.exact_step run
  refine ⟨run,?_,?_,Ledger.frame run,balance,supply,Ledger.preserves run⟩
  · simp [Ledger.step] at run
    exact run.1
  · unfold Ledger.step at run
    split at run
    · cases run
      exact fun _ => rfl
    · contradiction

def state (s : Ledger.State n) (bs : List (Batch n)) (x : Nat) :=
  book s ((bs.flatMap Batch.ops).take x)

theorem application (run : replayLedger s (bs.flatMap Batch.ops) = some t)
    (atOp : (bs.flatMap Batch.ops)[x]? = some op) :
    Transition (state s bs x) (state s bs (x+1)) op := by
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp atOp
  have path := run
  rw [← List.take_append_drop (x+1) (bs.flatMap Batch.ops),NativeScope.sequential] at path
  obtain ⟨after,pre,_⟩ := path
  have last := (FundingJournal.executed pre).closed
  rw [List.take_succ_eq_append_getElem bound,eq,NativeScope.sequential] at pre
  obtain ⟨before,first,one⟩ := pre
  have start := (FundingJournal.executed first).closed
  simp only [replayLedger,Ledger.run,Option.bind_eq_some_iff,Option.some.injEq,exists_eq_right] at one
  apply transition
  rwa [start,last] at one

/-- Indexed by a particular batch and local operation, including equal
operations repeated in the same call. Both ledgers are cut on each side. -/
structure Posted (layout : Layout n) (s t : Ledger.State n) (w endStore : Store)
    (ts : List Tagged) (bs : List (Batch n)) (k i : Nat) (b : Batch n) (op : Op n)
    (left right : List Tagged) (l z : Iroha.Ledger) : Prop where
  batch : bs[k]? = some b
  operation : b.ops[i]? = some op
  physical : ts = left ++ (true,layout.event op) :: right
  offset : (selected left).length = index bs k i
  unique : ∀ a : Nat, ∀ j : Nat, ∀ c other, bs[a]? = some c → c.ops[j]? = some other →
    index bs a j = (selected left).length → a = k ∧ j = i ∧ c = b ∧ other = op
  first : Cut layout s t w.numeric.ledger endStore.numeric.ledger l
    left ((true,layout.event op) :: right) bs
  last : Cut layout s t w.numeric.ledger endStore.numeric.ledger z
    (left ++ [(true,layout.event op)]) right bs
  effect : Effect layout op l z
  rules : Transition (state s bs (index bs k i)) (state s bs (index bs k i + 1)) op

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)

include history in
theorem posted (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op)
    (physical : ts = left ++ (true,layout.event op) :: right)
    (count : (selected left).length = index bs k i) :
    ∃ l z, Posted layout s (ledger s steps) w endStore ts bs k i b op left right l z := by
  have nonempty : bs ≠ [] := by intro empty; simp [empty] at slot
  obtain ⟨l,first⟩ := NativeLegs.atCut history nonempty physical
  have next : ts = (left ++ [(true,layout.event op)]) ++ right := by
    rw [List.append_assoc]; exact physical
  obtain ⟨z,last⟩ := NativeLegs.atCut history nonempty next
  have after := last.first.replayed
  rw [NativePosting.full_append,Iroha.replay_append,first.first.replayed] at after
  obtain ⟨u,done,finish⟩ := Iroha.replay_cons_ok after
  have same : u = z := by exact Except.ok.inj finish
  subst u
  refine ⟨l,z,slot,atOp,physical,count,?_,first,last,WireEffects.effect done,
    application (NativeScope.again history) (WireLocation.forward slot atOp)⟩
  intro a j c other pos item rank
  exact WireLocation.unique pos item slot atOp (rank.trans count)

open Lean in
run_elab do
  for name in #[`WireOperations.transition,
      `WireOperations.application,
      `WireOperations.posted] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireOperations

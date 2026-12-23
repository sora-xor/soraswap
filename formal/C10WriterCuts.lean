/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterChannels

/-!
Split a linked execution at a batch boundary. A following receipt
identifies the exact native balances, supplies and visible definitions
there. At the final boundary retain the auxiliary flow equations.
-/
namespace WriterCuts
open SoraSwap
open NativeC10WriterHistory (Linked paired)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged extras auxiliary)
open MultiSigner (Step ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open NativeC10Series (Replayed replayed)
open NativeC10Conservation (Closing opening closing)
open Native (credit debit)

set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w mid endStore : Store} {s t : Ledger.State n}
  {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
  {rows : List Row}

theorem split
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows) (i : Nat) :
    ∃ pre post left right mid front back,
      steps = pre ++ post ∧ ts = left ++ right ∧ ps = front ++ back ∧
      Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
        strict network p s w mid pre left (bs.take i) front (rows.take i) ∧
      Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
        strict network p (ledger s pre) mid endStore post right (bs.drop i) back (rows.drop i) := by
  induction history generalizing i with
  | nil p s w =>
    simp only [List.take_nil,List.drop_nil]
    exact ⟨[],[],[],[],w,[],[],rfl,rfl,rfl,.nil _ _ _,.nil _ _ _⟩
  | @cons ctx hist states j limit d w v z run xs tr caps names lit cs rs log call a req
      tail rest bs packets rows profile pair plan hub raw fuel record net released state more ih =>
    cases i with
    | zero =>
      exact ⟨[],_,[],_,w,[],_,rfl,rfl,rfl,.nil _ _ _,.cons record net released state more⟩
    | succ i =>
      obtain ⟨pre,post,left,right,mid,front,back,rfl,rfl,rfl,before,after⟩ := ih i
      refine ⟨run.xs ++ pre,post,NativeC10Settlement.tagged rs ++ left,right,mid,
        NativeC10Output.predict names lit (NativeC10Verification.publicInput run xs) ++ front,back,
        (List.append_assoc ..).symm,(List.append_assoc ..).symm,(List.append_assoc ..).symm,
        .cons record net released state before,?_⟩
      rw [SharedSeries.ledger_append]
      exact after

/-- Net neutrality permits equal nonzero auxiliary debits and credits
on accounts outside the protected set. -/
structure Neutral (layout : Layout n) (w : Store) (ts : List Tagged) : Prop where
  wallets : ∀ a j, auxiliary credit (layout.key a j) w.numeric.ledger ts =
    auxiliary debit (layout.key a j) w.numeric.ledger ts
  supply : ∀ a, Iroha.burnedBy (layout.id a) (extras ts) = 0

theorem exact_iff (close : Closing layout w mid ts t) :
    Matches layout t mid.numeric.ledger ↔ Neutral layout w ts := by
  constructor
  · intro same
    refine ⟨?_,?_⟩
    · intro a j
      have eq := close.wallets a j
      rw [same.balances] at eq
      exact (Nat.add_left_cancel eq).symm
    · intro a
      have eq := close.supply a
      rw [same.supply] at eq
      exact Nat.add_left_cancel eq
  · intro balanced
    refine ⟨close.definitions,?_,?_⟩
    · intro a
      simpa only [balanced.supply,Nat.add_zero] using close.supply a
    · intro a j
      have eq := close.wallets a j
      rw [balanced.wallets] at eq
      exact Nat.add_right_cancel eq

theorem empty
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows) (none : bs = []) :
    steps = [] ∧ ts = [] ∧ ps = [] ∧ rows = [] ∧ w = endStore := by
  subst bs
  cases history
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Cut (enc : Encoding) (chain : UInt16) (layout : Layout n) (protect : Users)
    (strict : Bool) (network : Bytes) (p : Population) (s : Ledger.State n) (w endStore : Store)
    (steps : List (Step p n)) (ts : List Tagged) (bs : List (Batch n)) (ps : List Packet)
    (rows : List Row) (i : Nat) (pre post : List (Step p n)) (left right : List Tagged)
    (mid : Store) (front back : List Packet) : Prop where
  stepsEq : steps = pre ++ post
  tagsEq : ts = left ++ right
  packetsEq : ps = front ++ back
  before : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
    strict network p s w mid pre left (bs.take i) front (rows.take i)
  after : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
    strict network p (ledger s pre) mid endStore post right (bs.drop i) back (rows.drop i)
  first : Replayed chain p enc layout protect s w mid pre left (bs.take i)
  last : Replayed chain p enc layout protect (ledger s pre) mid endStore post right (bs.drop i)
  closing : bs.take i ≠ [] → Closing layout w mid left (ledger s pre)
  exact : i < bs.length → Matches layout (ledger s pre) mid.numeric.ledger
  neutral : i < bs.length → Neutral layout w left
  terminal : bs.length ≤ i → post = [] ∧ right = [] ∧ back = [] ∧ mid = endStore

theorem boundary
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows) (i : Nat) :
    ∃ pre post left right mid front back, Cut enc chain layout protect strict network p
      s w endStore steps ts bs ps rows i pre post left right mid front back := by
  obtain ⟨pre,post,left,right,mid,front,back,stepsEq,tagsEq,packetsEq,before,after⟩ := split history i
  have one := (paired before).1
  have two := (paired after).1
  have same (inside : i < bs.length) : Matches layout (ledger s pre) mid.numeric.ledger :=
    opening two (fun h => (Nat.not_le_of_gt inside) (List.drop_eq_nil_iff.mp h))
  refine ⟨pre,post,left,right,mid,front,back,stepsEq,tagsEq,packetsEq,before,after,
    replayed (NativeC10History.series one),replayed (NativeC10History.series two),
    closing one,same,?_,?_⟩
  · intro inside
    by_cases none : bs.take i = []
    · rw [(empty before none).2.1]
      exact ⟨fun _ _ => rfl,fun _ => rfl⟩
    · exact (exact_iff (closing one none)).mp (same inside)
  · intro done
    obtain ⟨a,b,c,_,d⟩ := empty after (List.drop_eq_nil_of_le done)
    exact ⟨a,b,c,d⟩

theorem packetCount
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows) :
    ps.length = (bs.flatMap Batch.ops).length := by
  induction history with
  | nil => rfl
  | cons record _ _ _ _ ih =>
    rw [List.length_append,record.predicted,List.length_map,record.checked.capture.count,ih,
      record.receipt.browser.items,List.length_map,List.flatMap_cons,List.length_append]
    rfl

variable {i : Nat} {pre post : List (Step p n)} {left right : List Tagged} {front back : List Packet}

theorem Cut.packets
    (cut : Cut enc chain layout protect strict network p s w endStore steps ts bs ps rows
      i pre post left right mid front back) :
    let count := ((bs.take i).flatMap Batch.ops).length
    ps.take count = front ∧ ps.drop count = back := by
  rw [cut.packetsEq,← packetCount cut.before]
  exact ⟨List.take_left,List.drop_left⟩

theorem Cut.positive
    (cut : Cut enc chain layout protect strict network p s w endStore steps ts bs ps rows
      i pre post left right mid front back) (positive : 0 < i) (nonempty : bs ≠ []) :
    Closing layout w mid left (ledger s pre) := by
  apply cut.closing
  intro none
  exact (List.take_eq_nil_iff.mp none).elim (Nat.ne_of_gt positive) nonempty

/-- A protected mapped wallet has zero auxiliary turnover through any
boundary with a following batch. This includes credits as well as debits. -/
theorem Cut.guarded
    (cut : Cut enc chain layout protect strict network p s w endStore steps ts bs ps rows
      i pre post left right mid front back) (inside : i < bs.length)
    (a : Ledger.Asset) (j : Fin n) (guard : protect (layout.key a j).account = true) :
    auxiliary debit (layout.key a j) w.numeric.ledger left = 0 ∧
    auxiliary credit (layout.key a j) w.numeric.ledger left = 0 := by
  have none := cut.first.zero _ guard
  exact ⟨none,((cut.neutral inside).wallets a j).trans none⟩

open Lean in
run_elab do
  for name in #[`WriterCuts.split,
      `WriterCuts.exact_iff,
      `WriterCuts.empty,
      `WriterCuts.boundary,
      `WriterCuts.packetCount,
      `WriterCuts.Cut.packets,
      `WriterCuts.Cut.positive,
      `WriterCuts.Cut.guarded] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WriterCuts

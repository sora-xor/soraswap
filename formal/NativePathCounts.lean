/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSlice
import SoraSwap.PathJournal

/-!
Use the count and order policy in place of the path parser at receipt
review. For faithfully captured native executions, recover the ordered
kinds of the retained physical events from method, count and bridge bit.
-/
namespace SoraSwap.NativePathCounts
open Iroha (AccountId LedgerEvent)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeDisclosure (Verification Receipt capture verifier)
open NativeOwnerRules (Encoding)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open EffectAudit (Permits)
open AssetAccess (Entry)
open AssetPath (Rule)
open PathJournal (record expand label)
open NativePath (observe)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}

def audit (entries : List Entry) (cfg : Verification) (users : Directory) (allow : Permits n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (x : Receipt n) : Bool :=
  PathReceipt.review entries (x.notices.filterMap observe) &&
    NativeDisclosure.audit cfg users allow chain enc protect m x

theorem equivalent (counts : PathCounts.Checked entries table)
    (cfg : Verification) (users : Directory) (allow : Permits n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (x : Receipt n) :
    audit entries cfg users allow chain enc protect m x =
      NativePath.audit table cfg users allow chain enc protect m x := by
  rw [audit,NativePath.audit,PathReceipt.equivalent counts]

def admissible (entries : List Entry) (x : NativeSlice.Order) : Bool :=
  match x.2.mapM NativeSlice.kind with
  | none => false
  | some ks => !ks.isEmpty && entries.contains x.1 && PathCounts.permits x.1.name ks

theorem order (counts : PathCounts.Checked entries table) (x : NativeSlice.Order) :
    admissible entries x = NativeSlice.admissible table x := by
  unfold admissible NativeSlice.admissible
  cases x.2.mapM NativeSlice.kind
  · rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.contains_iff_mem,counts.matches,and_assoc]

def notices (x : Receipt n) := (x.notices.filterMap observe).map PathDisclosure.disclose

theorem kinds (m : Layout n) (log : AssetHistory.Journal n) :
    (NativeScale.events m log).mapM NativeSlice.kind = some ((log.map label).map Prod.snd) := by
  rw [NativeScale.events,NativeSlice.kinds]
  simp [label,AssetPath.kinds,Function.comp_def]

structure Result (entries : List Entry) (table : List Rule)
    (users : Directory) (s : Ledger.State n) (xs : List (Step p n)) (allow : Permits n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (w : Store) (cs : List Call) (rs : List Row) (z : Store) (x : Receipt n) : Prop where
  physical : NativePhysical.Report entries users s xs allow chain enc protect m w cs rs z
  ledger : NativeStorage.reconstruct (verifier p) allow chain enc protect m w.numeric.ledger x =
    .ok z.numeric.ledger
  posted : expand (notices x) = (AssetHistory.journal s (invocations xs)).map label
  length : ((notices x).map (fun v => v.2.1)).sum = ((trace (segments rs)).filter relevant).length
  ordered : ((trace (segments rs)).filter relevant).mapM NativeSlice.kind =
    some ((expand (notices x)).map Prod.snd)
  each : ∀ a call b t, invocations xs = a ++ call :: b →
    Ledger.run call.auth (AssetTrace.execute s a) call.ops = some t →
    AssetPath.Routed table call ∧ PathJournal.Batch (AssetTrace.execute s a) t call
  signed : ∀ pre e post, trace (segments rs) = pre ++ e :: post → relevant e = true →
    NativePhysical.Located w cs rs z pre e post ∧ NativePath.Source table s xs allow m pre e post

def Checked (entries : List Entry) (table : List Rule) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store),
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z → AssetPath.internal table s (invocations xs) = true →
    let x := capture s (inputs xs) protect w.numeric.ledger rs cs
    audit entries (verifier p) users allow chain enc protect m x = true →
    Result entries table users s xs allow chain enc protect m w cs rs z x

theorem verified (counts : PathCounts.Checked entries table)
    (prior : NativePath.Checked entries table) : Checked entries table := by
  intro n p users s xs allow chain enc protect m w cs rs z start safe budget exec privateOk
  dsimp only
  intro pass
  rw [equivalent counts] at pass
  have paths := ((NativePath.equivalent (w := w)).mp ⟨privateOk,pass⟩).1
  obtain ⟨physical,ledger,each,signed⟩ :=
    prior users s xs allow chain enc protect m w cs rs z start safe budget exec privateOk pass
  have stamped : notices (capture s (inputs xs) protect w.numeric.ledger rs cs) =
      record s (invocations xs) := by
    simp only [notices,capture,NativePath.projection,record]
  have posted := (congrArg expand stamped).trans (PathJournal.reconstruct counts paths)
  refine ⟨physical,ledger,posted,?_,?_,?_,signed⟩
  · rw [stamped,PathJournal.count,physical.order,NativeRealization.expected,NativeScale.events,
      List.length_map,List.length_map]
  · rw [physical.order,NativeRealization.expected,kinds,posted]
  · intro a call b t split run
    exact ⟨(each a call b t split run).1,PathJournal.batch counts paths split run⟩

end SoraSwap.NativePathCounts

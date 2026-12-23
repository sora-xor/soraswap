/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteIntent
import SoraSwap.SiteRecovery
import SoraSwap.PathJournal

/-!
For committed nonempty batches discard empty predictions. A fixed positive
width away from the two bridge alternatives fixes the operation kinds.
The whole-quote and conserved-intent proofs need no width assumption.
-/
namespace SoraSwap.BranchDirect
open SiteAgreement (quoted review disputed)
open SiteCandidates (Context forget candidates)
open SourceBatch (Inputs predict)
open AssetPath (Rule kinds)
open AssetAccess (Entry)
open PathCounts (expected permits)
open PathIntervals (Has)
open RequestBook (Ticket)
open Ledger (Op)

variable {n : Nat} {env : Inputs n} {key : Ticket} {xs ys : List (Op n)}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {root : String} {e : Context n}

def fixed (name : String) :=
  match expected name with
  | [span] => decide (span.2 ≤ max 1 span.1)
  | _ => false

def simple (name : String) :=
  fixed name && !PathDisclosure.bridge name && !review name

def direct (name : String) :=
  quoted name || name == AmountConsistency.root || simple name

def unique (e : Context n) (k : Ticket) :=
  SiteAgreement.single ((candidates e k.1 k.2).filter fun ops => !ops.isEmpty)

theorem unique_iff : unique e key = some xs ↔
    xs ∈ candidates e key.1 key.2 ∧ xs ≠ [] ∧
      ∀ ys ∈ candidates e key.1 key.2, ys ≠ [] → ys = xs := by
  rw [unique,SiteAgreement.single_iff ((SiteCandidates.distinct ..).sublist List.filter_sublist)]
  simp [and_assoc]

theorem width (one : fixed root = true) (left : Has (expected root) xs.length)
    (right : Has (expected root) ys.length) (x : xs ≠ []) (y : ys ≠ []) :
    xs.length = ys.length := by
  unfold fixed at one
  split at one
  · rename_i span eq
    rw [eq] at left right
    simp only [Has,List.mem_singleton,exists_eq_left] at left right
    have := of_decide_eq_true one
    have := List.length_pos_iff.mpr x
    have := List.length_pos_iff.mpr y
    omega
  contradiction

structure Ready (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop where
  counts : PathCounts.Checked entries table
  valid : SourceValidity.Checked entries table fs
  sites : SiteRecovery.Checked entries table fs

theorem forced (ok : Ready env.model.entries env.model.table env.model.functions)
    (paid : predict env key.1 key.2 = some xs) (active : xs ≠ [])
    {t : AssetIntent.Ticket} (read : WriterBody.restore env.users key.1 key.2 = some t)
    (mode : direct t.signature.root = true) : unique (forget env) key = some xs := by
  obtain ⟨a,r,result,allow,len⟩ := PathJournal.predict ok.counts ok.valid rfl rfl rfl paid
  have id := Option.some.inj (result.parsed.restored.symm.trans read)
  subst a
  apply unique_iff.mpr
  refine ⟨SiteCandidates.included paid,active,?_⟩
  intro ys mem nonempty
  simp only [direct,Bool.or_eq_true,beq_iff_eq] at mode
  rcases mode with (whole | fill) | ordinary
  · exact (SiteAgreement.single_iff (SiteCandidates.distinct ..) |>.mp
      (SiteAgreement.quoted_recovery result.parsed whole)).2 _ mem
  · exact (SiteAgreement.single_iff (SiteCandidates.distinct ..) |>.mp
      (SiteIntent.recovery result.parsed fill)).2 _ mem
  obtain ⟨w,other⟩ := SiteCandidates.exact.mp mem
  obtain ⟨b,u,fact,allowed,size⟩ :=
    PathJournal.predict (env := (forget env).atWord w) ok.counts ok.valid rfl rfl rfl other
  have eq : b = t := Option.some.inj (fact.parsed.restored.symm.trans read)
  subst b
  simp only [simple,Bool.and_eq_true,Bool.not_eq_true'] at ordinary
  have equal := width ordinary.1.1 size len nonempty active
  have shape : kinds ys = kinds xs := by
    apply (PathDisclosure.counts (.inr (PathCounts.permits_iff.mp allowed).2)
      (.inr (PathCounts.permits_iff.mp allow).2) ordinary.1.2).mp
    simp only [kinds,List.length_map,equal]
  have safe : disputed t.signature.root (kinds xs) = false := by
    cases h : disputed t.signature.root (kinds xs) with
    | false => rfl
    | true => exact (Bool.noConfusion (ordinary.2.symm.trans (SiteAgreement.flagged h)))
  have hit := (ok.sites env rfl rfl rfl _ _ _ _ _ result).forced safe
  exact (SiteAgreement.reconstruct_iff.mp hit).2 ((forget env).atWord w) rfl _ other shape

theorem census :
    (PathInventory.writers.filter fun r => direct r.1).length = 69 ∧
    (PathInventory.writers.filter fun r => simple r.1).length = 58 ∧
    (PathInventory.writers.filter fun r => !direct r.1).length = 18 := by decide +kernel

end SoraSwap.BranchDirect

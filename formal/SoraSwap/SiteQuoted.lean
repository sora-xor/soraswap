/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteStatement
import SoraSwap.SourceExamples

/-!
When every posted call is priced by a whole quote, the request order
and fixed inputs suffice to recover even histories with varying asset
types and repeated use of the same accounts. No kind hints are needed.
-/
namespace SoraSwap.SiteQuoted
open SiteCandidates (forget)
open SiteReplay (History Fits priced Realizable recover)
open SiteJournal (payments member)
open SiteAgreement (quoted)
open SourceReplay (requests)
open SourceAudit (Agrees keys)
open PostedHistory (Batch posted)
open SourceBatch (Inputs)
open Ledger (State)
open SignerTimeline (Population)
open MultiSigner (Step ledger)

variable {n : Nat} {p : Population} {s : State n} {env other : Inputs n}
  {b : Batch n} {bs : List (Batch n)} {xs : List (Step p n)} {hs : History n}

theorem one (valid : Agrees env b) (known : quoted b.name = true) :
    ∃ k, b.tag = some k ∧ SiteAgreement.recover (forget env) k.1 k.2 = some b.ops := by
  obtain ⟨i,q,tag,ok,calculated⟩ := valid
  refine ⟨(i,q),tag,?_⟩
  obtain ⟨t,r,parsed⟩ := SourceValidity.iff_parsed.mp ok
  obtain ⟨u,read,rest⟩ := Option.bind_eq_some_iff.mp calculated
  have same : u = t := Option.some.inj (read.symm.trans parsed.restored)
  subst u
  obtain ⟨ops,_,done⟩ := Option.bind_eq_some_iff.mp rest
  have name : t.signature.root = b.name := congrArg Batch.name (Option.some.inj done)
  exact SiteAgreement.quoted_recovery parsed (name.symm ▸ known)

theorem all (same : forget other = forget env) (fit : Fits (priced other) (keys bs) hs)
    (ok : ∀ b ∈ bs, Agrees env b) (known : ∀ b ∈ bs, quoted b.name = true) :
    hs = bs.map Batch.ops := by
  induction bs generalizing hs with
  | nil =>
    cases hs with
    | nil => rfl
    | cons => contradiction
  | cons b bs ih =>
    obtain ⟨k,tag,only⟩ := one (ok b List.mem_cons_self) (known b List.mem_cons_self)
    rw [show keys (b :: bs) = k :: keys bs by simp [keys,tag]] at fit
    cases hs with
    | nil => contradiction
    | cons ops rest =>
      have head : ops = b.ops := (SiteAgreement.recover_iff.mp only).2 other same ops fit.2.1
      have tail := ih fit.2.2 (fun x h => ok x (List.mem_cons_of_mem _ h))
        (fun x h => known x (List.mem_cons_of_mem _ h))
      rw [head,tail,List.map_cons]

theorem determined (ok : SourceCertificate.Result env s xs)
    (known : ∀ b ∈ posted s xs, quoted b.name = true)
    (real : Realizable (forget env) s (requests s xs) hs) : hs = payments s xs := by
  obtain ⟨other,same,fit⟩ := real.2.1
  exact all same fit ok.perBatch known

theorem complete (ok : SourceCertificate.Result env s xs)
    (known : ∀ b ∈ posted s xs, quoted b.name = true) :
    recover (forget env) s (requests s xs) = some (payments s xs) ∧
    ∀ w a, SiteStatement.report (forget env) s (requests s xs) w a =
      some ⟨SourceStatement.actual s xs w a,(ledger s xs).balance a w⟩ := by
  refine ⟨SiteReplay.unique.mpr ⟨(member ok.exact).1,fun _ => determined ok known⟩,?_⟩
  intro w a
  refine (SiteStatement.certified ok.exact).mpr ⟨?_,rfl⟩
  intro h valid
  rw [determined ok known valid,SiteStatement.posted]

section Hub
open N3xAuditExamples (history projected)
open N3xIntentExamples (opening units mintedPlan burnedPlan paidPlan paidLedger)
open SourceExamples (hubInput Hub)

set_option exponentiation.threshold 512
set_option maxRecDepth 4096

def Result (entries : List AssetAccess.Entry) (table : List AssetPath.Rule) :=
  let e := forget (hubInput entries table)
  let ks := N3xAuditResults.requests
  let ops := [mintedPlan.ops,burnedPlan.ops,paidPlan.ops]
  recover e opening ks = some ops ∧
  SiteReplay.applyBatch opening ops.flatten = some paidLedger ∧
  SiteStatement.report e opening ks 0 13 = some ⟨⟨units 36,units 36⟩,0⟩ ∧
  SiteStatement.report e opening ks 2 12 = some ⟨⟨0,units 3⟩,units 3⟩

theorem hub {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    (ok : Hub entries table) : Result entries table := by
  have whole : ∀ b ∈ posted opening history, quoted b.name = true := by
    rw [projected]
    intro b hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl <;> rfl
  obtain ⟨only,report⟩ := complete ok.1 whole
  have ks : requests opening history = N3xAuditResults.requests := rfl
  have batches : payments opening history = [mintedPlan.ops,burnedPlan.ops,paidPlan.ops] := rfl
  have run := (member ok.1.exact).2
  rw [ks,batches] at only
  rw [ks] at report
  rw [batches] at run
  exact ⟨only,run,report 0 13,report 2 12⟩

end Hub
end SoraSwap.SiteQuoted

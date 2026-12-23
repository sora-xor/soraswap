/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteAgreement
import SoraSwap.SiteBounds
import SoraSwap.SiteCensus

/-!
Identify every possible conflict between predictions with the same
request and operation kinds. The source site list may vary, but the
rest of the evidence, including the quote inputs, must stay fixed.
-/
namespace SoraSwap.SiteRecovery
open AssetAccess (Entry)
open AssetIntent (Ticket)
open AssetPath (Rule Site kinds)
open AssetBinding (Function Complete)
open CanonicalRequest (Request)
open SourceBatch (Inputs predict)
open SourceValidity (Result)
open SiteCandidates (forget candidates)
open SiteAgreement (quoted disputed review recover reconstruct)
open Ledger (Op)

variable {n : Nat} {env : Inputs n} {k : Nat} {q : Request}
  {ops xs : List (Op n)} {t : Ticket} {r : Rule}
  {entries : List Entry} {table : List Rule} {fs : List Function}

structure Evidence (env : Inputs n) (k : Nat) (q : Request) (ops : List (Op n)) (t : Ticket) : Prop where
  possible : ops ∈ candidates (forget env) k q
  price : quoted t.signature.root = true → recover (forget env) k q = some ops
  forced : disputed t.signature.root (kinds ops) = false →
    reconstruct (forget env) k q (kinds ops) = some ops
  conflict : reconstruct (forget env) k q (kinds ops) = none →
    review t.signature.root = true ∧
    ∃ input : Inputs n, forget input = forget env ∧
      ∃ xs, predict input k q = some xs ∧ kinds xs = kinds ops ∧ xs ≠ ops
  ceiling : ∀ a m, ∃ b, SiteBounds.peak (forget env) a m (k,q) = some b ∧ Accounting.sumFor a m ops ≤ b

theorem unique (result : Result env k q ops t r)
    (bindings : Complete env.model.table AssetSignatures.all env.model.functions)
    (rules : AssetRuleIdentity.Unique env.model.table) (census : SiteCensus.Checked env.model.table)
    (safe : disputed t.signature.root (kinds ops) = false)
    (mem : xs ∈ candidates (forget env) k q) (same : kinds xs = kinds ops) : xs = ops := by
  obtain ⟨w,hit⟩ := SiteCandidates.exact.mp mem
  obtain ⟨ticket,rule,p⟩ := SourceValidity.iff_parsed.mp hit
  have one : ticket = t := Option.some.inj (p.restored.symm.trans result.parsed.restored)
  subst ticket
  have eq : rule = r := result.onlyRule rule p.found p.name
  subst rule
  have price : SiteCandidates.price (forget env) t w = some xs := p.priced
  have actual : SiteCandidates.price (forget env) t (env.model.word t) = some ops :=
    (SiteCandidates.price_eq env t).trans result.parsed.priced
  by_cases paid : quoted t.signature.root = true
  · exact Option.some.inj (price.symm.trans ((SiteAgreement.price_fixed paid ..).trans actual))
  have small : r.entry.name ≠ AmountRoute.root := by
    rw [result.parsed.name]
    intro eq
    simp [quoted,eq] at paid
  have equal : w = env.model.word t := by
    apply Classical.byContradiction
    intro diff
    have h : w.map Site.kind = kinds ops := (p.kinds bindings).trans same
    obtain ⟨count,listed⟩ := (census.ambiguity rules result.parsed.found small).mpr
      ⟨w,env.model.word t,⟨p.runs,h⟩,⟨result.parsed.runs,result.order⟩,diff⟩
    rw [result.parsed.name] at listed
    have amb : disputed t.signature.root (kinds ops) = true :=
      Bool.and_eq_true_iff.mpr ⟨by simp [paid],List.any_eq_true.mpr
        ⟨_,listed,decide_eq_true ⟨rfl,rfl⟩⟩⟩
    rw [safe] at amb
    contradiction
  rw [equal] at price
  exact Option.some.inj (price.symm.trans actual)

theorem evidence (result : Result env k q ops t r)
    (bindings : Complete env.model.table AssetSignatures.all env.model.functions)
    (rules : AssetRuleIdentity.Unique env.model.table) (census : SiteCensus.Checked env.model.table) :
    Evidence env k q ops t := by
  have ok := SourceValidity.iff_parsed.mpr ⟨t,r,result.parsed⟩
  have force : disputed t.signature.root (kinds ops) = false →
      reconstruct (forget env) k q (kinds ops) = some ops := by
    intro safe
    apply SiteAgreement.reconstruct_iff.mpr
    refine ⟨⟨rfl,env,rfl,ok⟩,?_⟩
    intro input eq xs hit same
    exact unique result bindings rules census safe (SiteCandidates.range.mpr ⟨input,eq,hit⟩) same
  refine ⟨SiteCandidates.included ok,SiteAgreement.quoted_recovery result.parsed,force,?_,?_⟩
  · intro none
    refine ⟨SiteAgreement.flagged (shape := kinds ops) ?_,(SiteAgreement.conflict ok).mp none⟩
    cases h : disputed t.signature.root (kinds ops) with
    | true => rfl
    | false => rw [force h] at none; contradiction
  intro a m
  cases h : SiteBounds.peak (forget env) a m (k,q) with
  | none =>
    have impossible := SiteBounds.missing.mp h env rfl
    have clash := impossible.symm.trans ok
    contradiction
  | some b => exact ⟨b,rfl,(SiteBounds.maximum.mp h).2 env rfl ops ok⟩

def Checked (entries : List Entry) (table : List Rule) (fs : List Function) :=
  ∀ {n : Nat} (env : Inputs n), env.model.entries = entries → env.model.table = table →
    env.model.functions = fs → ∀ k q ops t r, Result env k q ops t r → Evidence env k q ops t

theorem verified (bindings : Complete table AssetSignatures.all fs)
    (rules : AssetRuleIdentity.Unique table) (census : SiteCensus.Checked table) :
    Checked entries table fs := by
  intro n env _ same covered k q ops t r ok
  subst table fs
  exact evidence ok bindings rules census

theorem predicted (c : Checked entries table fs)
    (valid : SourceValidity.Checked entries table fs)
    (base : env.model.entries = entries) (same : env.model.table = table)
    (covered : env.model.functions = fs) (ok : predict env k q = some ops) :
    ∃ t r, Result env k q ops t r ∧ Evidence env k q ops t := by
  obtain ⟨t,r,good⟩ := valid env base same covered k q ops ok
  exact ⟨t,r,good,c env base same covered k q ops t r good⟩

end SoraSwap.SiteRecovery

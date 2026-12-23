/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteAgreement

/-!
A fill can omit self-delivery and either zero input leg. Every accepted
alignment reads the same amount and fee rate at the first input leg.
Thus the fixed resolver determines the transfers and their roles even
when the solver receives the fee. This does not establish host state.
-/
namespace SoraSwap.SiteIntent
open AmountConsistency (start label conserved)
open AssetAlignment (align)
open AssetIntent (Ticket)
open AssetPath (Rule Site)
open CanonicalRequest (Request)
open SiteCandidates (forget)
open SiteAgreement (recover)
open SourceBatch (Inputs)

variable {n : Nat} {env : Inputs n} {k : Nat} {q : Request} {t : Ticket} {r : Rule}
  {fs : List AssetBinding.Function} {ρ : AssetInstruction.Resolution n}
  {u v : List Site} {xs ys : List (Ledger.Op n)}

theorem determined (root : t.signature.root = AmountConsistency.root)
    (first : align fs ρ t u xs = true) (second : align fs ρ t v ys = true) :
    xs = ys ∧ u.map (label fs) = v.map (label fs) := by
  obtain ⟨h,x,b,net,fee,head,_,left,right,_,roles,pay,_,has,stored⟩ :=
    conserved root (Bool.and_eq_true_iff.mp first).2
  obtain ⟨g,y,c,due,cost,read,_,one,two,_,names,ops,_,hit,seen⟩ :=
    conserved root (Bool.and_eq_true_iff.mp second).2
  have same : h = g := Option.some.inj (head.symm.trans read)
  subst g
  obtain ⟨amount,rate⟩ := stored (start h) (Nat.le_refl _) has
  obtain ⟨other,otherRate⟩ := seen (start h) (Nat.le_refl _) hit
  have equal : x = y := by simpa using amount.symm.trans other
  have bps : b = c := Int.ofNat_inj.mp (by simpa using rate.symm.trans otherRate)
  cases equal
  cases bps
  have solver : net = due := Option.some.inj (left.symm.trans one)
  have fees : fee = cost := Option.some.inj (right.symm.trans two)
  subst due cost
  exact ⟨pay.trans ops.symm,roles.trans names.symm⟩

theorem recovery (parsed : SourceValidity.Parsed env k q xs t r)
    (root : t.signature.root = "intents.settlement_router.fill_intent") :
    recover (forget env) k q = some xs := by
  apply (SiteAgreement.single_iff (SiteCandidates.distinct ..)).mpr
  refine ⟨SiteCandidates.included (SourceValidity.iff_parsed.mpr ⟨t,r,parsed⟩),?_⟩
  intro ys mem
  obtain ⟨word,hit⟩ := SiteCandidates.exact.mp mem
  obtain ⟨ticket,_,seen⟩ := SourceValidity.iff_parsed.mp hit
  have same : ticket = t := Option.some.inj (seen.restored.symm.trans parsed.restored)
  subst ticket
  exact (determined root seen.aligned parsed.aligned).1

end SoraSwap.SiteIntent

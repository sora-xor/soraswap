/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsJourney
import SoraSwap.NoticeCoverage

/-!
One signed asset history for the entire factory, including exercises
after a final oracle result. Oracle publications have independent Entry
authorization and the host supplies them outside the asset user log.
-/
namespace SoraSwap.OptionsRecorded
open OptionsJourney (Event trace run At)
open OptionsStream (Frame)
open OptionsNotices (Applied Signed)
open OptionsPrivacy (policy exercise)
open OptionsPosted (Manager State)
open SignerTimeline (Population)
open PrincipalCheckpoint (Checkpoint)
open RequestSigning.Projection (Network)
open AssetPermit (Approval)
open NoticeTrace (notices steps)
open MultiSigner (Call events ledger invocations)
open WireList (Capture)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {sc : Ledger.Asset → Nat}
  {s u z : Frame n m p} {chain : UInt16} {net : Network}
  {ins : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Event pop n m p)} {vs : List Capture}
  {x : Call n}

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start : Checkpoint n) (xs : List (Event pop n m p)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s : Frame n m p) := do
  let last ← NoticeAudit.review chain net env ins guard start (trace xs) vs
  let z ← run sc (policy env book) s xs
  return (last,z)

theorem passes :
    review chain net env ins guard start xs vs sc book s = some (last,z) ↔
    NoticeAudit.review chain net env ins guard start (trace xs) vs = some last ∧
    run sc (policy env book) s xs = some z := by
  simp [review,Option.bind_eq_some_iff]

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Event pop n m p)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s z : Frame n m p) : Prop where
  coverage : NoticeCoverage.Result chain net env ins guard start last (trace xs) vs
  initial : OptionsStream.At sc s s start.native.balances
  product : run sc (policy env book) s xs = some z
  closing : At sc s z last.native.balances
  prefixes : ∀ l r, xs = l ++ r →
    ∃ u mid, run sc (policy env book) s l = some u ∧
      At sc s u mid.native.balances ∧
      NoticeCoverage.Result chain net env ins guard start mid (trace l)
        (vs.take (notices (trace l)).length)
  calls : ∀ l x r, xs = l ++ .item (.user (.invoke x true)) :: r →
    ∃ u w a route actor act,
      run sc (policy env book) s l = some u ∧
      OptionsNotices.step sc u.manager (policy env book) u.book (PostedHistory.batch x) = some w ∧
      run sc (policy env book) ⟨u.manager,w⟩ r = some z ∧
      Applied (policy env book) u.manager u.book x w a route actor act ∧
      Signed chain net env ins guard start last (trace xs) (trace l) (trace r) vs x w.ledger a ∧
      At sc s u (ledger start.native.balances (steps (trace l))) ∧
      OptionsStream.At sc ⟨u.manager,w⟩ ⟨u.manager,w⟩ w.ledger ∧
      Ledger.run (LedgerScale.checked sc x.inv.auth) u.book.ledger x.inv.ops = some w.ledger ∧
      OptionsScale.Request sc u.manager u.book act ∧ At sc ⟨u.manager,w⟩ z last.native.balances

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n m p : Nat} {pop : Population} (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy) (start last : Checkpoint n)
    (xs : List (Event pop n m p)) (vs : List Capture) (sc : Ledger.Asset → Nat)
    (book : List (Approval n)) (s z : Frame n m p),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    (∀ k, pop.fields k = BodyCodec.decode) → AssetTrace.Mapped entries (invocations (steps (trace xs))) →
    OptionsStream.At sc s s start.native.balances →
    review chain net env ins guard start xs vs sc book s = some (last,z) →
    Result chain net env ins guard start last xs vs sc book s z

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (coverage : NoticeCoverage.Checked entries table fs) :
    Checked entries table fs := by
  intro n m p pop chain net env ins guard start last xs vs sc book s z ee te fe codec mapped initial ok
  obtain ⟨pass,ran⟩ := passes.mp ok
  obtain ⟨proof,checkpoints⟩ := coverage chain net env ins guard start last (trace xs) vs
    ee te fe codec mapped pass
  have h := proof.audit
  have closing : At sc s z last.native.balances :=
    h.balances.symm ▸ OptionsJourney.kept initial h.status ran
  refine ⟨proof,initial,ran,closing,?_,?_⟩
  · intro l r loc
    obtain ⟨u,first,_⟩ := OptionsJourney.cut ran loc
    have split : trace xs = trace l ++ trace r := by simp [loc,trace]
    obtain ⟨mid,pre,_⟩ := checkpoints (trace l) (trace r) split
    exact ⟨u,mid,first,pre.audit.balances.symm ▸
      OptionsJourney.kept initial pre.audit.status first,pre⟩
  intro l x r loc
  have place : trace xs = trace l ++ .invoke x true :: trace r := by simp [loc,trace]
  obtain ⟨head,out,paid,tail⟩ := NoticeTrace.occurrence h.status place
  obtain ⟨t,done,signed⟩ := proof.calls _ _ _ place
  cases Option.some.inj (done.symm.trans paid)
  obtain ⟨u,v,pre,one,rest⟩ := OptionsJourney.occurrence ran loc
  obtain ⟨w,step,rfl⟩ := Option.map_eq_some_iff.mp one
  have before := OptionsJourney.kept initial head pre
  obtain ⟨after,checked,a,route,actor,act,app,args⟩ :=
    OptionsNotices.advance before.current.scale before.current.product done step
  have restart : OptionsStream.At sc ⟨u.manager,w⟩ ⟨u.manager,w⟩ out :=
    ⟨rfl,before.current.scale,after.restart⟩
  have later := OptionsJourney.kept restart tail rest
  have eq := after.balances
  subst out
  have closingLedger := later.current.product.balances.symm.trans closing.current.product.balances
  exact ⟨u,w,a,route,actor,act,pre,step,rest,app,OptionsNotices.signed signed app,before,restart,checked,args,
    closingLedger ▸ later⟩

end SoraSwap.OptionsRecorded

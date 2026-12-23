/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityCoverage

/-! The chronological event group, the call's original effect and the
authorized invocation agree on the same intermediate ledger. -/
namespace SoraSwap.QuantityLink
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open QuantityCoverage (Authority Evidence Verified Joint)
open MultiSigner (Step Directory Call ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State Op)
open AssetEmission (Rules)
open EventIdentity (Index)
open EffectAudit (Permits batches expected)
open EventLink (label Recorded)

variable {n : Nat} {pop : Population}
  {auth : Authority} {pin : Pin} {entries : List AssetAccess.Entry} {users : Directory}
  {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive} {s t : State n}
  {xs l tail : List (Step pop n)} {allow : Permits n} {plans : QuantitySource.Directory}
  {e : Evidence} {u v : World} {actual : List Bytes} {x : Call n}
  {left right : List (Op n)} {o : Op n}

theorem replay {b : KeyedAssets.Checkpoint} {p m : AssetEmission.Presence}
    {js : AssetHistory.Journal n} {rows : List EventProjection.Indexed}
    (seen : EventJournal.Realized r b s p js rows t m) :
    AssetReplay.replay s js = some t := by
  induction seen with
  | nil => rfl
  | cons i valid paid more ih => rw [AssetReplay.cons,paid]; exact ih

theorem admitted {grant : Ledger.Admit n} (paid : Ledger.step grant s o = some t) :
    Ledger.step (fun _ _ => true) s o = some t := by
  have eq := (Ledger.exact_step paid).1
  unfold Ledger.step at paid ⊢
  rw [eq] at paid
  exact paid

theorem prior {grant : Ledger.Admit n} (x : Call n) (ran : Ledger.run grant s left = some t) :
    AssetReplay.replay s (label x left) = some t := by
  induction left generalizing s with
  | nil => exact ran
  | cons y rest ih =>
    obtain ⟨a,step,more⟩ := Option.bind_eq_some_iff.mp ran
    change AssetReplay.replay s ((x.inv.entry,y) :: label x rest) = _
    rw [AssetReplay.cons,admitted step]
    exact ih more

theorem signed (pass : Verified auth pin entries users r d derive s xs allow plans e u v actual)
    (part : xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (atOp : x.inv.ops = left ++ o :: right) :
    let i := (batches s (inputs l)).length
    KeyedJournal.Posted (e.transactions.source auth.toAuthority) pin e.cut e.transactions.records
      derive s l x allow ∧
    ∃ y p k req a z m pos,
      Joint auth e pin pop.fields i x y ∧
      x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧ plans k req.val = some p ∧
      SpendAudit.Origin k l req ∧
      Ledger.run x.inv.auth (ledger s l) left = some a ∧ Ledger.step x.inv.auth a o = some z ∧
      Ledger.Backed a ∧ Ledger.Backed z ∧
      QuantityTape.Accounted pin.network r.keys e.tokens p y a z o (QuantityTape.count left)
        (QuantityTape.registrations left) ∧
      AssetEmission.eligible r e.tables o = true ∧ Recorded actual pos (AssetEmission.group r m a z o) := by
  obtain ⟨y,p,k,req,linked,tag,issued,plan,origin,tape⟩ :=
    QuantityCoverage.signed pass part ran (by simp [atOp])
  rw [atOp] at tape
  obtain ⟨a,z,start,paid,accounted⟩ := QuantityTape.position tape
  obtain ⟨posted,a',m,z',pos,_,_,path,valid,step,emission,_⟩ :=
    EventLink.signed pass.events part ran atOp
  have accepted := pass.accepted
  rw [part] at accepted
  have pathOk := replay path
  have priorOk := prior x start
  have before := pathOk
  rw [AssetReplay.append,EffectAudit.authorized (EffectAudit.accept_prefix accepted),
    AssetReplay.reconstruct] at before
  change AssetReplay.replay (ledger s l) (label x left) = some a' at before
  cases Option.some.inj (priorOk.symm.trans before)
  cases Option.some.inj ((admitted paid).symm.trans step)
  have backing := (AssetReplay.reconciles pathOk).1 pass.backed
  exact ⟨posted,y,p,k,req,a,z,m,pos,linked,tag,issued,plan,origin,start,paid,backing,
    Ledger.preserves paid backing,accounted,valid,emission⟩

end SoraSwap.QuantityLink

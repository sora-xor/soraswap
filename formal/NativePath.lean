/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStorage
import SoraSwap.AssetPathAudit

/-!
Check principal order using just the existing notices. Only the host
checks the distinction between an empty success and a rollback. The
private test and the reduced verifier together imply source membership
and a successful path for each committed invocation, by position.
-/
namespace SoraSwap.NativePath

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
open AssetPath (Rule Certified Observation kinds AtSite Allowed)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {users : Directory} {s : Ledger.State n} {xs : List (Step p n)} {allow : Permits n}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {w z : Store} {cs : List Call} {rs : List Row}

def observe : NativeInput.Notice n → Option Observation
  | .invoke e _ ops => some (e,kinds ops)
  | _ => none

theorem projection (s : Ledger.State n) (xs : List (Step p n)) :
    (NativeInput.capture s (inputs xs)).filterMap observe = AssetPath.views s (invocations xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | observe e =>
      cases e with
      | send j ev => cases ev <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change (NativeInput.capture s (.invoke x :: inputs ys)).filterMap observe =
        AssetPath.views s (x.inv :: invocations ys)
      rw [NativeInput.capture,AssetPath.views,AssetPath.posted,Ledger.commit]
      cases h : Ledger.run x.inv.auth s x.inv.ops with
      | none => exact congrArg ((x.inv.entry,[]) :: ·) (ih s)
      | some t => exact congrArg ((x.inv.entry,kinds x.inv.ops) :: ·) (ih t)

def audit (table : List Rule) (cfg : Verification) (users : Directory) (allow : Permits n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (x : Receipt n) : Bool :=
  AssetPath.review table (x.notices.filterMap observe) &&
    NativeDisclosure.audit cfg users allow chain enc protect m x

theorem equivalent :
    (AssetPath.internal table s (invocations xs) = true ∧
      audit table (verifier p) users allow chain enc protect m
        (capture s (inputs xs) protect w.numeric.ledger rs cs) = true) ↔
    (AssetPath.audit table s (invocations xs) = true ∧
      NativeDisclosure.audit (verifier p) users allow chain enc protect m
        (capture s (inputs xs) protect w.numeric.ledger rs cs) = true) := by
  simp only [audit,capture,projection,AssetPath.audit,Bool.and_eq_true,and_assoc]

/-- A site is a possible source location. Repeated equal operations are
    aligned by both prefix and suffix, within the call and on the ledger. -/
def Source (table : List Rule) (s : Ledger.State n) (xs : List (Step p n)) (allow : Permits n)
    (m : Layout n) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ a x b first o last final k req,
    xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
    Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
    AtSite table x.inv first o last ∧ Allowed x.inv.entry (kinds x.inv.ops) ∧
    m.event o = e ∧
    pre.filter relevant = NativeScale.events m (AssetHistory.journal s (invocations a)) ++
      first.map m.event ∧
    post.filter relevant = last.map m.event ++
      NativeScale.events m (AssetHistory.journal final (invocations b)) ∧
    x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
    SpendAudit.Origin k a req ∧ (∀ i, ¬ SignerTimeline.Before (MultiSigner.events xs) i (.key k))

theorem source {pre post : List LedgerEvent} {e : LedgerEvent}
    (cert : Certified entries table) (ok : AssetPath.audit table s (invocations xs) = true)
    (h : NativePhysical.Signed entries users s xs allow chain enc protect m pre e post) :
    Source table s xs allow m pre e post := by
  obtain ⟨a,x,b,first,o,last,final,k,req,history,split,run,_,here,before,after,tag,
    permitted,origin,_,hidden,_⟩ := h
  have partition : invocations xs = invocations a ++ x.inv :: invocations b := by
    rw [history,invocations,List.filterMap_append]
    rfl
  have path := AssetPath.committed ok partition run
  exact ⟨a,x,b,first,o,last,final,k,req,history,split,run,path.locate split,cert.allowed path,
    here,before,after,tag,permitted,origin,hidden⟩

def Checked (entries : List Entry) (table : List Rule) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store),
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z → AssetPath.internal table s (invocations xs) = true →
    let receipt := capture s (inputs xs) protect w.numeric.ledger rs cs
    audit table (verifier p) users allow chain enc protect m receipt = true →
    NativePhysical.Report entries users s xs allow chain enc protect m w cs rs z ∧
    NativeStorage.reconstruct (verifier p) allow chain enc protect m w.numeric.ledger receipt =
      .ok z.numeric.ledger ∧
    (∀ a x b t, invocations xs = a ++ x :: b →
      Ledger.run x.auth (AssetTrace.execute s a) x.ops = some t →
      AssetPath.Routed table x ∧ Allowed x.entry (kinds x.ops)) ∧
    ∀ pre e post, trace (segments rs) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧ Source table s xs allow m pre e post

theorem verified (approved : AssetAccess.approved entries) (cert : Certified entries table) :
    Checked entries table := by
  intro n p users s xs allow chain enc protect m w cs rs z start safe budget exec privateOk
  dsimp only
  intro pass
  obtain ⟨paths,ok⟩ := (equivalent (w := w)).mp ⟨privateOk,pass⟩
  have mapped := cert.mapped paths
  have physical := NativePhysical.verified approved users s xs allow chain enc protect m
    w cs rs z mapped start safe budget exec ok
  have storage := NativeStorage.verified approved users s xs allow chain enc protect m
    w cs rs z mapped start safe budget exec ok
  refine ⟨physical,storage.1,?_,?_⟩
  · intro a x b t split run
    have path := AssetPath.committed paths split run
    exact ⟨path,cert.allowed path⟩
  · intro pre e post split hit
    obtain ⟨located,signed⟩ := physical.each pre e post split hit
    exact ⟨located,source cert paths signed⟩

end SoraSwap.NativePath

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Provenance
import NativeC10Refusal

/-!
A post-handler publication failure vetoes the modeled completion.
Even a change at the last writer rolls back the preceding effects
and leaves the lifecycle marker unchanged.
-/
namespace SoraSwap.NativeC10Unpublished
open CodeC10Policy (Loaded)
open CodeC10HostQueue (Effect)
open CodeC10Registry (Verified)
open NativeC10Registry (Context State Capture Attested observe attested)
open NativeC10Authority (Invocation path Authorized)
open NativeC10Identity (Snapshot)
open NativeC10Publisher (Policy trust Encoded)
open NativeC10Manifest (Manifest)
open NativeC10Provenance (Seal attestation)
open NativeC10Handlers (Handled)
open NativeC10Routing (Domains dispatch)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call perform)
open NativeDirect (Row)
open NativeC10Completion (World Outcome queue run)
open NativeC10Hook (Storage Cursor host select commit atStep)

variable {files : List Loaded} {codes : List Nat} {ctx : Context} {enc : Encoding}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {s : State} {snap : Snapshot} {pol : Policy} {space : UInt64} {record : Manifest}

inductive Fault (pol : Policy) (files : List Loaded) (snap : Snapshot) (space : UInt64)
    (record : Manifest) : Prop where
  | unsigned : record.provenance = none → Fault pol files snap space record
  | refused {sig} : record.provenance = some sig →
      pol.verify sig.key record.body.complete sig.signature = false →
      Fault pol files snap space record
  | oversized : pol.limit < record.body.complete.length → Fault pol files snap space record
  | payload : ¬ Encoded files pol.limit record.body record.body.complete →
      Fault pol files snap space record
  | changed {prior ctx file old other} : Seal other files ctx prior snap space file old →
      old.body ≠ record.body → Fault pol files snap space record

theorem excluded {nested actor} (ok : Verified files codes)
    (fixed : ctx.publication = trust files codes pol)
    (decoded : NativeC10Address.dataspace snap.address = some space.toNat)
    (current : s.catalog.registered ⟨space,snap.code⟩ = some record)
    (bad : Fault pol files snap space record) :
    ¬ Attested files ctx enc s snap nested actor := by
  intro att
  obtain ⟨j,f,a,proof⟩ := attestation ok fixed att
  have eq := UInt64.toNat_inj.mp (Option.some.inj (proof.address.decoded.symm.trans decoded))
  subst j
  cases Option.some.inj (proof.registered.symm.trans current)
  obtain ⟨_,_,_,_,signed,_⟩ := proof.method
  obtain ⟨_,sig,_,found,valid,_⟩ := signed.evidence
  obtain ⟨packet,frame,typed,built⟩ := signed.payload
  cases bad with
  | unsigned missing => rw [missing] at found; contradiction
  | refused source no =>
    cases Option.some.inj (found.symm.trans source)
    exact Bool.false_ne_true (no.symm.trans valid)
  | oversized exceeds => exact (Nat.not_lt_of_ge frame.admitted) exceeds
  | payload broken =>
    exact broken ⟨rfl,packet,f,snap.code,frame,typed,
      congrArg NativeC10Manifest.Fields.code signed.fields,proof.file,signed.image,built⟩
  | changed old differs => exact differs (old.stable ok proof).2.2

variable {n : Nat} {states : Capture} {i : Invocation} {p : Storage} {read : NativeC10Live.Observe}
  {m : Layout n} {d : Domains} {w x y : Store} {pre tail : List (Effect n)} {e : Effect n}
  {c : Call} {cs : List Call} {rs : List Row} {t : World Cursor} {j : Nat}

theorem cursor (before : Handled m d w pre cs rs x)
    (done : queue (host i read p m d) (atStep i read p j w) pre = some t) :
    t = atStep i read p (j + pre.length) x := by
  induction before generalizing j with
  | done => exact (Option.some.inj done).symm
  | @cons w u v e c r es cs rs hit _ first _ ih =>
    obtain ⟨_,_,next,step,_,_,rest⟩ := NativeC10Completion.cons.mp done
    have atNext : next = atStep i read p (j+1) u := by
      symm
      apply Option.some.inj
      exact Eq.trans (by simp [host,atStep,hit,first.ok,Except.toOption]) step
    subst next
    rw [List.length_cons,show j + (es.length + 1) = j + 1 + es.length by omega]
    exact ih rest

theorem revoked (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    (stale : ¬ Authorized i (read (pre.length+1) y) e.origin) (result : Outcome) :
    commit i read states p m d w result (pre ++ e :: tail) = (w,p.markers 0 w,none) := by
  apply NativeC10Hook.refused
  cases choice : select i read states w with
  | none => exact Or.inl rfl
  | some hook =>
    refine Or.inr ⟨hook,rfl,?_⟩
    cases done : run (host i read p m d) hook result (atStep i read p 0 w) (pre ++ e :: tail) with
    | none => rfl
    | some out =>
      obtain ⟨_,_,_,_,_,pass,_⟩ := NativeC10Completion.applied.mp done
      obtain ⟨a,b,first,_,_,step,_,check,_⟩ := NativeC10Completion.position pass
      have eq := cursor before first
      rw [Nat.zero_add] at eq
      subst a
      have next : atStep i read p (pre.length+1) y = b := by
        apply Option.some.inj
        exact Eq.trans (by simp [host,atStep,hit,success,Except.toOption]) step
      subst b
      exact (stale (NativeC10Authority.authorized.mp check)).elim

theorem rollback (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : Verified files codes) (fixed : ctx.publication = trust files codes pol)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    {parents children} (found : path i e.origin = some (parents ++ snap :: children))
    (decoded : NativeC10Address.dataspace snap.address = some space.toNat)
    (current : (states (pre.length+1) y).catalog.registered ⟨space,snap.code⟩ = some record)
    (bad : Fault pol files snap space record) (result : Outcome) :
    commit i (observe files codes ctx enc states) states p m d w result (pre ++ e :: tail) =
      (w,p.markers 0 w,none) := by
  apply revoked before hit success
  intro authorized
  obtain ⟨_,_,live,_⟩ := (authorized.linked found).position
  exact excluded ok fixed decoded current bad (attested coverage ok selectors live)

end SoraSwap.NativeC10Unpublished

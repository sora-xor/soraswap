/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Registered

/-!
Refusal cases for a changed registry or newly effective emergency hold
in the store after a successful handler. These results apply at any
position of the retained batch, including the last operation.
-/
namespace SoraSwap.NativeC10Refusal
open CodeC10Policy (Loaded)
open CodeC10HostQueue (Effect)
open NativeC10Registry (Context State Capture Attested observe attested)
open NativeC10Authority (Invocation path)
open NativeC10Identity (Snapshot)
open NativeC10Live (Gate)
open NativeC10Revocation (commit)
open NativeC10Handlers (Handled)
open NativeC10Routing (Domains dispatch)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call perform)
open NativeDirect (Row)

variable {files : List Loaded} {codes : List Nat} {ctx : Context} {enc : Encoding}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {s : State} {snap : Snapshot}

inductive Refused (ctx : Context) (s : State) (snap : Snapshot) : Prop where
  | missing : s.records snap.address = none → Refused ctx s snap
  | invalid {r} : s.records snap.address = some r →
      NativeC10Lifecycle.valid r.control = false → Refused ctx s snap
  | contained {r} : s.records snap.address = some r →
      NativeC10Lifecycle.held ctx.height r.control = true → Refused ctx s snap
  | unrouted : ctx.root = none → Refused ctx s snap
  | foreignSpace {d} : ctx.root = some (.privateSpace d) →
      NativeC10Address.dataspace snap.address ≠ some d.toNat → Refused ctx s snap
  | wrongWorld {d} : ctx.root = some (.privateSpace d) →
      (s.currentSpace ≠ some d ∨ s.transaction ≠ some d) → Refused ctx s snap
  | corrupt {d : UInt64} : NativeC10Address.dataspace snap.address = some d.toNat →
      (let k := NativeC10Manifest.Key.mk d snap.code
      s.catalog.baseline k = true ∨ s.catalog.profile k ≠ some ctx.publication.c10Profile ∨
      s.catalog.registered k = none ∨ s.catalog.stored k = none ∨
      (∃ m, s.catalog.registered k = some m ∧ NativeC10Manifest.verify ctx.publication k m = false) ∨
      (∃ b, s.catalog.stored k = some b ∧
        NoritoChecksum.read (CallArtifact.code b.bytes) ≠ snap.code)) → Refused ctx s snap

theorem incompatible {nested actor} (bad : Refused ctx s snap) :
    ¬ Attested files ctx enc s snap nested actor := by
  intro proof
  obtain ⟨r,found,active,_⟩ := proof.intact
  obtain ⟨space,file,t,m,_,address,located,_⟩ := proof.selected
  cases bad with
  | missing absent => rw [absent] at found; contradiction
  | invalid eq failed =>
    cases Option.some.inj (eq.symm.trans found)
    exact Bool.false_ne_true (failed.symm.trans (NativeC10Lifecycle.validation.mpr active.control))
  | contained eq held =>
    cases Option.some.inj (eq.symm.trans found)
    exact Bool.false_ne_true ((NativeC10Lifecycle.outside.mpr active.safe).symm.trans held)
  | unrouted eq =>
    have root := address.root
    simp [eq] at root
  | foreignSpace root foreign =>
    obtain ⟨eq,_⟩ := NativeC10Registry.isolated address root
    exact foreign (by rw [← eq]; exact address.decoded)
  | wrongWorld root stale =>
    obtain ⟨_,tx,world⟩ := NativeC10Registry.isolated address root
    exact stale.elim (fun h => h world) (fun h => h tx)
  | @corrupt d decoded change =>
    have eq : d = space := UInt64.toNat_inj.mp (Option.some.inj (decoded.symm.trans address.decoded))
    subst d
    rcases change with h|h|h|h|⟨other,hit,rejected⟩|⟨b,hit,mismatch⟩
    · exact Bool.false_ne_true (located.unambiguous.symm.trans h)
    · exact h located.profile
    · rw [located.catalog] at h; contradiction
    · rw [located.stored] at h; contradiction
    · cases Option.some.inj (hit.symm.trans located.catalog)
      exact Bool.false_ne_true (rejected.symm.trans (NativeC10Manifest.signed.mpr located.signer))
    · obtain ⟨_,stored,_,hash,_⟩ := located.bytes
      cases Option.some.inj (stored.symm.trans hit)
      exact mismatch hash.symm

variable {n : Nat} {states : Capture} {i : Invocation} {gate : Gate}
  {m : Layout n} {d : Domains} {w x y : Store} {pre : List (Effect n)} {e : Effect n}
  {c : Call} {cs : List Call} {rs : List Row}

theorem rollback (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    {parents children} (found : path i e.origin = some (parents ++ snap :: children))
    (bad : Refused ctx (states (pre.length+1) y) snap) (tail : List (Effect n)) :
    commit i (observe files codes ctx enc states) gate m d w (pre ++ e :: tail) = (w,none) := by
  apply NativeC10Revocation.late before hit success
  intro current
  obtain ⟨_,_,live,_⟩ := (current.linked found).position
  exact incompatible bad (attested coverage ok selectors live)

end SoraSwap.NativeC10Refusal

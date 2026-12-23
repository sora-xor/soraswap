/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Live
import NativeC10Transaction

/-!
A stale entrypoint check aborts the entire modeled deployed instruction
batch. Even a successful last native handler cannot authorize its own
commit after revocation. Charges outside the modeled batch are separate.
-/
namespace SoraSwap.NativeC10Revocation
open NativeC10Authority (Invocation Authorized path)
open NativeC10Live (Observe Gate Admitted Guarded check verify)
open NativeC10Routing (Domains dispatch)
open NativeC10Transaction (settle Record)
open NativeC10Handlers (Handled)
open NativeProgram (Store Call perform)
open NativeScale (Layout)
open CodeC10HostQueue (Effect)
open NativeDirect (Row segments)

variable {n : Nat}

def commit (i : Invocation) (read : Observe) (gate : Gate) (m : Layout n)
    (d : Domains) (w : Store) (es : List (Effect n)) : Store × Option Record :=
  if verify i read gate m d w es then
    match settle m d w es with
    | some (v,r) => (v,some r)
    | none => (w,none)
  else (w,none)

variable {i : Invocation} {read : Observe} {gate : Gate} {m : Layout n}
  {d : Domains} {w x y v : Store} {pre : List (Effect n)} {e : Effect n}
  {post : List (Effect n)} {c : Call} {cs : List Call} {rs : List Row} {j : Nat}

theorem committed (done : Handled m d w pre cs rs v)
    (ok : NativeC10Live.Audited i read gate m d w pre cs rs v) :
    commit i read gate m d w pre = (v,some ⟨none,NativeEffects.trace (segments rs)⟩) := by
  simp [commit,(NativeC10Live.verified done).mpr ok,NativeC10Transaction.settled done]

theorem advance (before : Handled m d w pre cs rs x)
    (pass : check i read gate m d j w (pre ++ post) = true) :
    check i read gate m d (j + pre.length) x post = true := by
  induction before generalizing j with
  | done => exact pass
  | @cons _ _ _ _ _ _ es _ _ hit _ first _ ih =>
    simp only [List.cons_append,check,hit,first.ok,Bool.and_eq_true] at pass
    rw [List.length_cons,show j + (es.length + 1) = j + 1 + es.length by omega]
    exact ih pass.2.2

theorem necessary (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    (pass : verify i read gate m d w (pre ++ e :: post) = true) :
    Admitted i gate pre.length (read pre.length x) e.origin ∧
    Admitted i gate pre.length (read (pre.length + 1) y) e.origin := by
  have h := advance before (Bool.and_eq_true_iff.mp pass).2
  simp only [Nat.zero_add,check,hit,success,Bool.and_eq_true,NativeC10Authority.authorized] at h
  exact ⟨h.1.2,h.2.1.2⟩

theorem late (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    (stale : ¬ Authorized i (read (pre.length + 1) y) e.origin) (tail : List (Effect n)) :
    commit i read gate m d w (pre ++ e :: tail) = (w,none) := by
  unfold commit
  split
  · rename_i pass
    exact (stale (necessary before hit success pass).2.1).elim
  · rfl

theorem revoked (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    {parents children snap name}
    (found : path i e.origin = some (parents ++ snap :: children))
    (named : snap.auth = .permission name)
    (absent : NativeC10Grants.lookup (read (pre.length + 1) y).grants snap.caller
      (.instanceGrant snap.address name) ≠ some true) (tail : List (Effect n)) :
    commit i read gate m d w (pre ++ e :: tail) = (w,none) := by
  apply late before hit success
  intro current
  obtain ⟨_,_,live,_⟩ := (current.linked found).position
  exact absent (NativeC10Grants.exactGrant.mpr (live.named named))

theorem changed (before : Handled m d w pre cs rs x)
    (hit : dispatch m d e = some c) (success : perform x c = .ok y)
    {parents children snap}
    (found : path i e.origin = some (parents ++ snap :: children))
    (different : let a := read pre.length x
                 let b := read (pre.length+1) y
                 a.binding snap.address ≠ b.binding snap.address ∨
                 a.current snap.address ≠ b.current snap.address ∨
                 a.reverse snap.address ≠ b.reverse snap.address) (tail : List (Effect n)) :
    commit i read gate m d w (pre ++ e :: tail) = (w,none) := by
  unfold commit
  split
  · rename_i pass
    obtain ⟨prior,after⟩ := necessary before hit success pass
    obtain ⟨_,_,_,bind,code,aliasEq⟩ := prior.1.rechecked after.1 found
    rcases different with a | b | c
    · exact (a bind).elim
    · exact (b code).elim
    · exact (c aliasEq).elim
  · rfl

end SoraSwap.NativeC10Revocation

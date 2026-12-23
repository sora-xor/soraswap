/- SPDX-License-Identifier: Apache-2.0 -/
import NativeActors

/-!
Count successful mint calls, independent of quantity. Follow the actual
numeric family through account admission, fees, observation and settlement.
A separate authority or a new family supplied at a handler boundary cannot
inherit these results without a connection to the preceding state.
-/
namespace SoraSwap.NativeMintFrame

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open MintCache (Coherent)

/-- The definition policy, promotion map, last lookup slot and the list of
    SCCP escrow accounts that must survive even admission fees and observation. -/
def cache (s : State) := (s.mintability, s.mintCache, s.lastMint, s.custody.sccpRoutes)

private theorem same {s t : State} (eq : cache t = cache s) (hc : Coherent s) :
    Coherent t ∧ t.mintability = s.mintability := by
  simp only [cache, Prod.mk.injEq] at eq
  obtain ⟨policy,table,last,_⟩ := eq
  refine ⟨⟨?_,?_⟩,policy⟩
  · intro d m h
    rw [policy]
    exact hc.map d m (table ▸ h)
  · intro d m h
    rw [policy]
    exact hc.slot d m (last ▸ h)

variable {w u : W}

private theorem settled {k} (h : (settle k).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  rw [settle, Prog.run_lift] at h
  split at h <;> cases h
  rfl

private theorem observed {k} (h : (observe k).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold observe at h
  obtain ⟨_,step,rfl⟩ := mutate_ok.mp h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at step
  repeat' split at step
  all_goals cases step <;> rfl

private theorem debited {k q} (h : DebitSuccess k q w u) :
    cache u.fam = cache w.fam := by
  obtain ⟨_,_,_,_,_,fee,_,_,seen⟩ := h
  have eq := settled fee
  exact (observed seen).trans eq

private theorem credited {k q} (h : CreditSuccess k q w u) :
    cache u.fam = cache w.fam := by
  obtain ⟨_,_,_,_,fee,_,_,seen⟩ := h
  have eq := settled fee
  exact (observed seen).trans eq

private theorem controls {k r} (h : (updateControl k r).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold updateControl at h
  obtain ⟨_,m,fee,after⟩ := bind_ok_iff.mp h
  obtain ⟨_,step,rfl⟩ := mutate_ok.mp after
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at step
  split at step <;> cases step
  exact settled (u := m) fee

private theorem moved {p} (h : (principal p).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold principal at h
  simp only [bind_ok_iff, view_ok_iff, readResult_ok, require_ok_iff, move_ok_iff,
    modifyFam_ok_iff] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,⟨_,_,rfl⟩,_,_,rfl,_,m,src,dst⟩ := h
  have unchanged (l p rows s) : cache (applyIndices l p rows s) = cache s := by
    unfold applyIndices
    split <;> rfl
  have first := observed src
  simp only [unchanged] at first
  split at dst
  · exact (observed dst).trans first
  · rw [(pure_ok_iff.mp dst).2]
    exact first

private theorem retail {x} (h : (putRetail x).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold putRetail at h
  obtain ⟨_,step,rfl⟩ := mutate_ok.mp h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at step
  split at step <;> cases step
  rfl

private theorem persisted {p} (h : (persistPlan p).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold persistPlan at h
  cases hc : p.controlAfter <;> cases hr : p.retail <;>
    simp only [hc, hr, bind_ok_iff, pure_ok_iff] at h
  · obtain ⟨_,_,⟨_,rfl⟩,_,rfl⟩ := h
    rfl
  · obtain ⟨_,_,⟨_,rfl⟩,payment⟩ := h
    exact retail payment
  · obtain ⟨_,_,adjust,_,rfl⟩ := h
    exact controls adjust
  · obtain ⟨_,_,adjust,payment⟩ := h
    exact (retail payment).trans (controls adjust)

private theorem applied {p} (h : (applyPlan p false).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  obtain ⟨r,n,x,y,record,src,dst,pay,save⟩ := applyPlan_window h
  have logged : cache r.fam = cache w.fam := by
    unfold Recorded at record
    split at record
    · unfold recordPayment at record
      obtain ⟨_,step,rfl⟩ := mutate_ok.mp record
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at step
      split at step <;> cases step
      rfl
    · rw [(pure_ok_iff.mp record).2]
  rw [persisted save, moved pay, settled dst, settled src, logged]

private theorem wrapped {a call p}
    (h : Transcript.Wrapped transcriptLens maintenanceLens a call [p.toTranscript]
      (applyPlan p false) w () u) : cache u.fam = cache w.fam := by
  obtain ⟨_,_,_,_,_,_,body,rfl⟩ := h
  have eq := applied body
  exact eq

private theorem feeTransferFrame {a d s t q} (h : (feeTransfer a d s t q).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold feeTransfer at h
  simp only [bind_ok_iff, read_ok, view_ok_iff, prepare_ok, wrap, Transcript.wrap_ok] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,_,_,prep,_,_,⟨_,rfl⟩,body⟩ := h
  obtain ⟨_,_,_,_,_,receive,_,src,dst,_⟩ := prep
  obtain ⟨_,rfl⟩ := read_ok.mp receive
  exact (wrapped body).trans ((settled dst).trans (settled src))

private theorem feeBurnFrame {a s q} (h : (feeBurn a s q).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold feeBurn at h
  simp only [bind_ok_iff, read_ok] at h
  obtain ⟨_,_,⟨_,rfl⟩,_,_,fee,_,_,⟨_,rfl⟩,_,_,charged,control⟩ := h
  have after := (debited ((debit_ok ..).mp charged)).trans (settled fee)
  split at control
  · exact (controls control).trans after
  · rw [(pure_ok_iff.mp control).2]
    exact after

private theorem admission {a d hint} (h : (admit a d hint).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  unfold admit at h
  rw [Admission.exec_ok_iff] at h
  split at h
  · rw [h]
  · obtain ⟨_,m,_,fee,_,rfl⟩ := h
    change cache m.fam = cache w.fam
    unfold Admission.feeResult at fee
    split at fee
    · rw [fee]
    · unfold charge at fee
      obtain ⟨_,_,keys,act⟩ := bind_ok_iff.mp fee
      obtain ⟨_,rfl⟩ := read_ok.mp keys
      split at act
      · exact feeBurnFrame act
      · exact feeTransferFrame act

theorem transfer_frame {a s t q} (ok : (Transfer.exec a s t q).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  obtain ⟨_,_,_,_,_,prep,_,body⟩ := (Transfer.ok ..).mp ok
  obtain ⟨_,_,_,_,_,receive,_,src,dst,_⟩ := prep
  exact (wrapped body).trans ((settled dst).trans ((settled src).trans (admission receive)))

theorem transfer {a s t q} (ok : (Transfer.exec a s t q).run w = .ok ((),u))
    (coherent : Coherent w.fam) :
    Coherent u.fam ∧ ∀ d, u.fam.mintability d = w.fam.mintability d := by
  obtain ⟨final,eq⟩ := same (transfer_frame ok) coherent
  exact ⟨final,fun d => by rw [eq]⟩

theorem burn_frame {a k q} (ok : (Burn.exec a k q).run w = .ok ((),u)) :
    cache u.fam = cache w.fam := by
  obtain ⟨_,_,_,_,body⟩ := (Burn.ok ..).mp ok
  exact debited body

theorem burn {a k q} (ok : (Burn.exec a k q).run w = .ok ((),u))
    (coherent : Coherent w.fam) :
    Coherent u.fam ∧ ∀ d, u.fam.mintability d = w.fam.mintability d := by
  obtain ⟨final,eq⟩ := same (burn_frame ok) coherent
  exact ⟨final,fun d => by rw [eq]⟩

private theorem bindOk {α β : Type} (x : Except Err α) (f : α → Except Err β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

private theorem promotedRoutes {l s d value t}
    (h : MintCache.read l s d = .ok (value,t)) :
    t.custody.sccpRoutes = s.custody.sccpRoutes := by
  have fromMap (ok : MintCache.fromMap l s d = .ok (value,t)) :
      t.custody.sccpRoutes = s.custody.sccpRoutes := by
    unfold MintCache.fromMap at ok
    split at ok
    · cases ok; rfl
    · simp only [bindOk, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_,_,eq⟩ := ok
      cases eq
      rfl
  unfold MintCache.read at h
  split at h
  · split at h
    · cases h
      unfold MintCache.promote
      split <;> rfl
    · exact fromMap h
  · exact fromMap h

theorem admission_routes {a d hint} (ok : (admit a d hint).run w = .ok ((),u)) :
    u.fam.custody.sccpRoutes = w.fam.custody.sccpRoutes := by
  exact congrArg (fun x => x.2.2.2) (admission ok)

theorem mint_routes {a k q} (ok : (Mint.exec a k q).run w = .ok ((),u)) :
    u.fam.custody.sccpRoutes = w.fam.custody.sccpRoutes := by
  obtain ⟨_,_,_,m,n,_,adm,_,token,body⟩ := (Mint.ok ..).mp ok
  have post : u.fam.custody.sccpRoutes = n.fam.custody.sccpRoutes :=
    congrArg (fun x => x.2.2.2) (credited body)
  rw [post,← admission_routes adm]
  obtain ⟨_,checked,rfl⟩ := mutate_ok.mp token
  unfold MintCache.checkMint at checked
  rw [bindOk] at checked
  obtain ⟨⟨mode,after⟩,read,out⟩ := checked
  have sameRoutes := promotedRoutes read
  cases mode <;> simp only [bindOk,pure,Except.pure,Except.ok.injEq] at out
  all_goals first
    | cases out <;> exact sameRoutes
    | obtain ⟨_,_,_,_,eq⟩ := out <;> cases eq <;> exact sameRoutes

/-- The first lookup, promotion and fast slot have the same policy as the
    backing definition. A successful write only changes the selected one. -/
private theorem changes {l s t key} (ok : MintCache.checkMint l s key = .ok t)
    (coherent : Coherent s) (d : AssetDefId) :
    if key = d then consume (s.mintability d) = .ok (t.mintability d)
    else t.mintability d = s.mintability d := by
  unfold MintCache.checkMint at ok
  rw [bindOk] at ok
  obtain ⟨⟨m,u⟩,read,out⟩ := ok
  obtain ⟨policies,_,agree⟩ := MintCache.read_facts read
  have exactKey := (agree coherent).1
  cases m with
  | infinitely =>
    cases out
    rw [policies]
    by_cases eq : key = d
    · subst d
      simp [exactKey, consume]
    · simp [eq]
  | never => contradiction
  | once | limited =>
    simp only [bindOk,pure,Except.pure,Except.ok.injEq] at out
    obtain ⟨_,_,next,consumption,rfl⟩ := out
    by_cases eq : key = d
    · subst d
      simpa [MintCache.store, replace, policies, exactKey] using consumption
    · simp [MintCache.store, replace, policies, eq, Ne.symm eq]

theorem mint {a k q} (ok : (Mint.exec a k q).run w = .ok ((),u))
    (coherent : Coherent w.fam) :
    Coherent u.fam ∧ ∀ d,
      if k.definition = d then consume (w.fam.mintability d) = .ok (u.fam.mintability d)
      else u.fam.mintability d = w.fam.mintability d := by
  obtain ⟨_,_,_,m,n,_,adm,_,token,body⟩ := (Mint.ok ..).mp ok
  obtain ⟨prior,before⟩ := same (admission adm) coherent
  obtain ⟨final,after⟩ := same (credited body) (token_cache_preserved token prior)
  refine ⟨final,fun d => ?_⟩
  rw [after, ← before]
  obtain ⟨_,checked,rfl⟩ := mutate_ok.mp token
  exact changes checked prior d

end SoraSwap.NativeMintFrame

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeMintFrame.transfer_frame, `SoraSwap.NativeMintFrame.transfer,
      `SoraSwap.NativeMintFrame.admission_routes, `SoraSwap.NativeMintFrame.mint_routes,
      `SoraSwap.NativeMintFrame.burn_frame, `SoraSwap.NativeMintFrame.burn, `SoraSwap.NativeMintFrame.mint] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked mint cache coherence and remaining mint calls across complete numeric handlers"

/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantPayment

/-! For a protected debit, identify the exact global wallet in the raw
D7 record, its root signer, the distinct executing contract and the
asset-specific grant immediately before the native handler. -/
namespace GrantDebit
open SoraSwap
open GrantRecord (Env Tx Result)
open GrantWriter (Point)
open GrantPayment (Link)
open StateRoot (Bytes)
open QuantityFact (Fact)
open QuantitySource (Entry)
open PurposePlan (Policy)
open PurposeContract (Data)
open PurposeFrames (Instruction)
open SignerTimeline (Population)
open Ledger (Op State)
open NativeProgram (Store)
open NativeC10Consent (guarded)
open NativeC10Delegation (token)
open NativeWallet (paid)
open GrantWallet (charged)
open CodeC10HostQueue (Input)

variable {n : Nat} {pop : Population}
  {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {actual : List Bytes}
  {policy : Policy} {y : Entry} {i j : Nat} {x : MultiSigner.Call n}
  {left right : List (Op n)} {o : Op n} {a b : State n}
  {raw : Fact Bytes} {f : Fact Nat} {is : List (Input n)} {h : Input n}
  {instr : Instruction} {tx : Tx n} {s t : Store} {z : Result n} {p : Point n} {k : Fin n}

theorem amount (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr
    tx s t z p) (charge : charged o = some k) :
    paid (env.layout.key o.asset k) (env.layout.event o) = f.amount := by
  have exact := link.payment.effect.original.exact
  cases o with
  | mk asset act =>
    cases act <;> simp [charged] at charge
    all_goals
      subst k
      cases Option.some.inj exact
      simp [NativeScale.Layout.event,paid]

theorem protection (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr
    tx s t z p) (charge : charged o = some k)
    (guard : guarded env.protect tx.invocation.caller (env.layout.key o.asset k).account = true) :
    let key := env.layout.key o.asset k
    let pk := pop.verification z.approval.ticket.key
    let ledger := p.before.numeric.authz
    let actor := NativeC10Address.subject env.enc p.leaf.address
    key.account = tx.invocation.caller ∧ key.account = NativeOwnerRules.owner env.enc pk ∧
    key.account ≠ actor ∧ key.scope = .global ∧
    GrantWallet.debit raw = some (GrantWallet.global (AccountHeader.identifier pk)
      (c.r.keys.definition o.asset)) ∧
    NativeC10Delegated.Enforced true tx.invocation.caller key (env.layout.event o)
      p.before p.call p.native ∧
    ∃ perm, token key (env.layout.event o) = some perm ∧
      (perm ∈ ledger.direct actor ∨
        ∃ role ∈ ledger.roles actor, ∃ ps, ledger.rolePerms role = some ps ∧ perm ∈ ps) := by
  have positive : 0 < paid (env.layout.key o.asset k) (env.layout.event o) := by
    rw [amount link charge]
    exact link.payment.effect.amount.2
  have op := link.site.ops
  rw [← link.site.call] at op
  have enforce := GrantWriter.delegated link.site.issued link.site.native op _ positive guard
  have owner := enforce.payer.trans link.site.issued.signatures.ownerKey
  rw [link.site.profile] at owner
  obtain ⟨id,bound⟩ := link.keys k (GrantWallet.included charge)
  have identity := GrantLayout.signer bound owner
  have debit := GrantWallet.debited link.payment.effect.original charge
  change GrantWallet.debit raw = some (c.r.keys.wallet o.asset k) at debit
  rw [← bound.encoded,identity] at debit
  have different := enforce.separate
  have permission := NativeC10Delegation.exact_iff.mp (enforce.strictGrant rfl)
  rw [link.site.native.writer.actor] at different permission
  exact ⟨enforce.payer,owner,Ne.symm different,enforce.scope,debit,enforce,permission⟩

/-- Decode the token back to the exact physical definition name and
account, distinguishing transfers and burns even for the same wallet. -/
theorem payload (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr
    tx s t z p) (charge : charged o = some k)
    (guard : guarded env.protect tx.invocation.caller (env.layout.key o.asset k).account = true) :
    let signer := NativeOwnerRules.owner env.enc (pop.verification z.approval.ticket.key)
    let actor := NativeC10Address.subject env.enc p.leaf.address
    let ledger := p.before.numeric.authz
    ∃ perm, token (env.layout.key o.asset k) (env.layout.event o) = some perm ∧
      (perm ∈ ledger.direct actor ∨
        ∃ role ∈ ledger.roles actor, ∃ ps, ledger.rolePerms role = some ps ∧ perm ∈ ps) ∧
      perm.name = (match o.action with | .burn .. => "CanBurnAsset" | _ => "CanTransferAsset") ∧
      perm.scope = [signer.id,I105Radix.number (QuantityLifecycle.aid (c.r.keys.definition o.asset))] ∧
      GrantLayout.recover ⟨perm.scope.getD 1 0⟩ = c.r.keys.definition o.asset := by
  obtain ⟨_,account,_,scope,_,_,perm,tok,held⟩ := protection link charge guard
  refine ⟨perm,tok,held,?_⟩
  have decoded : perm.name = (match o.action with | .burn .. => "CanBurnAsset" | _ => "CanTransferAsset") ∧
      perm.scope = Iroha.Isi.Asset.Numeric.tokenKey (env.layout.key o.asset k) := by
    cases o with
    | mk asset action =>
      cases action <;> simp [charged] at charge
      all_goals
        subst k
        simp [NativeScale.Layout.event,token] at tok
        cases tok
        exact ⟨rfl,rfl⟩
  refine ⟨decoded.1,?_⟩
  rw [decoded.2,Iroha.Isi.Asset.Numeric.tokenKey,account,scope,env.layout.definition]
  exact ⟨by rw [link.definition.identity]; rfl,link.definition.physical⟩

theorem privateKey (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr
    tx s t z p) :
    let key := z.approval.ticket.key
    x.tag = some (key,z.request) ∧ pop.verification key = EdPublic.derive (pop.secret key) ∧
    ∀ j item, CredentialGuard.Contains tx.run.p CredentialGuard.allUsers item →
      ¬ SharedObserver.Before (MultiSigner.events tx.run.xs) j item := by
  have paired := link.site.issued.signatures.profile
  rw [link.site.profile] at paired
  exact ⟨by rw [← link.site.call]; exact link.site.issued.receipt.browser.identified,
    paired,link.site.issued.signatures.hidden⟩

end GrantDebit

open Lean in
run_elab do
  for name in #[
      `GrantDebit.amount,
      `GrantDebit.protection,
      `GrantDebit.payload,
      `GrantDebit.privateKey] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

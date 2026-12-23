/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantDebit
import NativeC10UserSet
import SoraSwap.PurposeRevocation

/-! Direct-key statements for protected global wallets. A successful
check identifies the account from the requested physical bytes. Compare
all actual batch keys for that account explicitly. No injectivity of
public-key hashing is assumed. -/
namespace GrantOwner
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
open PurposeReader (Ticket)
open PurposeRelease (Server)
open Ledger (Op State)
open NativeProgram (Store)
open CodeC10HostQueue (Input)
open NativeOwnerRules (owner)
open NativeC10UserSet (agrees)
open EffectAudit (batches)
open SignerAudit (inputs)

variable {n : Nat} {pop : Population}

def signers (c : Data pop n) :=
  (batches c.s (inputs c.xs)).filterMap fun x => x.tag.map fun r => pop.verification r.1

def check (env : Env n) (c : Data pop n) (server : Server n) (x : Ticket n) :=
  let k := env.layout.key x.asset x.wallet
  GrantLayout.inventory env c x.asset &&
    GrantLayout.check env c.r.keys c.d x.asset x.wallet &&
    decide (env.chain.toNat = server.chain ∧ x.reader.scope = none ∧
      x.reader.account = k.account.id ∧ k.account = owner env.enc x.reader.key) &&
    env.protect k.account && agrees env.enc (signers c) x.reader.key

structure Owner (env : Env n) (c : Data pop n) (server : Server n) (x : Ticket n) : Prop where
  definition : GrantLayout.Covered env c x.asset
  wallet : GrantLayout.Bound env c.r.keys c.d x.asset x.wallet (AccountHeader.identifier x.reader.key.val)
  chain : env.chain.toNat = server.chain
  scope : x.reader.scope = none
  account : x.reader.account = (env.layout.key x.asset x.wallet).account.id
  protectedAccount : env.protect (env.layout.key x.asset x.wallet).account = true
  keys : ∀ pk ∈ signers c, owner env.enc pk = owner env.enc x.reader.key → pk = x.reader.key

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {actual : List Bytes}
  {policy : Policy} {y : Entry} {i j : Nat} {x : MultiSigner.Call n} {server : Server n}
  {left right : List (Op n)} {o : Op n} {a b : State n} {ticket : Ticket n}
  {raw : Fact Bytes} {f : Fact Nat} {is : List (Input n)} {h : Input n}
  {instr : Instruction} {tx : Tx n} {s t : Store} {z : Result n} {p : Point n}

theorem checked (ok : check env c server ticket = true) : Owner env c server ticket := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,NativeC10UserSet.agrees_iff] at ok
  obtain ⟨⟨⟨⟨inventory,valid⟩,chain,scope,account,owned⟩,guard⟩,keys⟩ := ok
  obtain ⟨id,link⟩ := GrantLayout.bound valid
  cases GrantLayout.signer link owned
  exact ⟨GrantLayout.covered inventory,link,chain,scope,account,guard,keys⟩

theorem debit (own : Owner env c server ticket)
    (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s t z p)
    (charge : GrantWallet.charged o = some ticket.wallet)
    (asset : o.asset = ticket.asset) :
    let key := env.layout.key ticket.asset ticket.wallet
    key.account = tx.invocation.caller ∧
    pop.verification z.approval.ticket.key = ticket.reader.key ∧
    x.tag = some (z.approval.ticket.key,z.request) ∧
    GrantWallet.debit raw = some (c.r.keys.wallet ticket.asset ticket.wallet) ∧
    NativeWallet.paid key (env.layout.event o) = f.amount ∧
    NativeC10Delegation.Exact p.before p.native.actor key (env.layout.event o) = true ∧
    p.native.actor ≠ key.account := by
  have guard : NativeC10Consent.guarded env.protect tx.invocation.caller
      (env.layout.key o.asset ticket.wallet).account = true := by
    simp [NativeC10Consent.guarded,asset,own.protectedAccount]
  obtain ⟨payer,who,_,_,_,enforced,_⟩ := GrantDebit.protection link charge guard
  have tag := (GrantDebit.privateKey link).1
  have mem : pop.verification z.approval.ticket.key ∈ signers c :=
    List.mem_filterMap.mpr ⟨x,List.mem_of_getElem? link.site.selected,by simp [tag]⟩
  rw [asset] at payer who enforced
  have same := own.keys _ mem (who.symm.trans own.wallet.account)
  have wallet := GrantWallet.debited link.payment.effect.original charge
  change GrantWallet.debit raw = some (c.r.keys.wallet o.asset ticket.wallet) at wallet
  have exact := GrantDebit.amount link charge
  rw [asset] at wallet exact
  exact ⟨payer,same,tag,wallet,exact,enforced.strictGrant rfl,enforced.separate⟩

theorem fromRaw (own : Owner env c server ticket)
    (link : Link env c jobs actual policy y i j x left o right a b raw f is h instr tx s t z p)
    (key : GrantWallet.debit raw = some (c.r.keys.wallet ticket.asset ticket.wallet)) :
    GrantWallet.charged o = some ticket.wallet ∧ o.asset = ticket.asset := by
  cases charge : GrantWallet.charged o with
  | some k =>
    have same := GrantWallet.debited link.payment.effect.original charge
    change GrantWallet.debit raw = some (c.r.keys.wallet o.asset k) at same
    obtain ⟨_,physical⟩ := link.keys k (GrantWallet.included charge)
    have found := physical.slot
    rw [Option.some.inj (same.symm.trans key),own.wallet.slot] at found
    obtain ⟨asset,wallet⟩ := Prod.mk.inj (Option.some.inj found)
    exact ⟨congrArg some wallet.symm, asset.symm⟩
  | none =>
    have move := link.payment.effect.decoded
    rw [PurposeEffect.decode,PurposeEffect.amount,
      (QuantityFact.original link.payment.effect.original.original).2.2.2.2.1] at move
    cases o with
    | mk a act =>
      cases act <;> simp [GrantWallet.charged] at charge
      all_goals
        cases choice : raw.change <;>
          simp [GrantWallet.debit,choice,PurposeEffect.extract,EventRecovery.move] at key move

end GrantOwner

open Lean in
run_elab do
  for name in #[
      `GrantOwner.checked,
      `GrantOwner.debit,
      `GrantOwner.fromRaw] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

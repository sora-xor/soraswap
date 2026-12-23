/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantSeries

/-! One published writer at an exact principal position. The working
subject is the leaf contract. The caller of the root keeps the enrolled
signing key. A nested leaf has its own immediate caller. -/
namespace GrantWriter
open SoraSwap
open GrantRecord (Env Tx Result Issued registry read column)
open NativeProgram (Store)
open NativeC10Identity (Snapshot)
open NativeC10Grants (Granted)
open NativeC10Delegated (Writer Enforced)
open NativeC10Routing (actor)
open CodeC10Events (Event)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Effect)
open MultiSigner (Row journal)
open Ledger (Op)
open GrantBook (site)
open GrantAddress (account)

variable {n : Nat}

structure Point (n : Nat) where
  event : Event Word String
  effect : Effect n
  call : NativeProgram.Call
  native : NativeDirect.Row
  before : Store
  after : Store
  parents : List Snapshot
  leaf : Snapshot

def item (z : Result n) (o : Op n) : Row n := ⟨z.call.tag,z.call.inv.entry,o⟩

structure Live (env : Env n) (tx : Tx n) (s : Store) (z : Result n)
    (left : List (Op n)) (o : Op n) (right : List (Op n)) (p : Point n) : Prop where
  writer : Writer compiled registryCodes signingBytes (NativeC10EdPublisher.both tx.history)
    (registry env tx) tx.states tx.invocation env.enc env.chain env.layout tx.domains s
    tx.run tx.view z.calls z.rows (left.map (item z)) (item z o) (right.map (item z))
    p.event p.effect p.call p.native p.before p.after p.parents p.leaf
  permit : NativeC10GrantCheck.permits true tx.invocation.caller p.before
    p.native.actor p.native.segment.operation = true
  deployed : NativeC10Registered.Deployed (registry env tx) z.request p.leaf.address
  authority : p.effect.origin.authority = (NativeC10Address.subject env.enc p.leaf.address).id
  indexed : (column tx)[left.length]? =
    some (some ⟨site p.event,p.effect.origin,account p.leaf.address⟩)
  valid : CodeC10Events.Valid compiled p.event

variable {env : Env n} {tx : Tx n} {z : Result n} {s t : Store}
  {p : Point n} {left right : List (Op n)} {o : Op n}

theorem locate (ok : Issued env tx s t z) (atOp : z.call.inv.ops = left ++ o :: right) :
    ∃ p, Live env tx s z left o right p := by
  have cut : journal tx.run.s tx.run.xs =
      left.map (item z) ++ item z o :: right.map (item z) := by
    rw [ok.receipt.browser.items,atOp,List.map_append,List.map_cons]
    rfl
  obtain ⟨event,e,c,native,a,b,parents,leaf,link,permit⟩ := NativeC10Delegated.writer
    everyMessage imageCoverage ok.receipt.publication ok.receipt.native
    ok.receipt.admission ok.receipt.grants cut
  have deployed := ok.receipt.network.every e (List.mem_of_getElem? link.effectAt)
    parents leaf [] link.trail
  have same := link.position.actor.2.symm.trans link.actor
  have indexed := GrantRecord.atRow (tx := tx) link.eventAt link.effectAt link.trail
  rw [List.length_map] at indexed
  exact ⟨⟨event,e,c,native,a,b,parents,leaf⟩,link,permit,deployed,
    congrArg Iroha.AccountId.id same,indexed,ok.checked.valid event (List.mem_of_getElem? link.eventAt)⟩

theorem delegated (ok : Issued env tx s t z) (live : Live env tx s z left o right p)
    (atOp : z.call.inv.ops = left ++ o :: right) (k : Iroha.AssetKey)
    (charged : 0 < NativeWallet.paid k (env.layout.event o))
    (guarded : NativeC10Consent.guarded env.protect tx.invocation.caller k.account = true) :
    Enforced true tx.invocation.caller k (env.layout.event o) p.before p.call p.native := by
  have payer := ok.receipt.safe.payer o
    (by rw [ok.receipt.browser.operations,atOp]; simp) k charged guarded
  exact NativeC10Delegated.enforced live.writer live.permit
    (payer.trans ok.signatures.ownerKey) charged payer

theorem issuance (ok : Issued env tx s t z) (live : Live env tx s z left o right p)
    (supply : AssetTrace.kind o.action ≠ .transfer) :
    p.leaf.auth = .permission "AssetOps" ∧
    Granted (read env tx left.length p.before).grants p.leaf.caller
      (.instanceGrant p.leaf.address "AssetOps") ∧
    Granted (read env tx (left.length+1) p.after).grants p.leaf.caller
      (.instanceGrant p.leaf.address "AssetOps") ∧
    NativeC10Selection.method p.event ∈ AssetAccess.issuers (AssetTrace.kind o.action) ∧
    (read env tx left.length p.before).binding p.leaf.address =
      (read env tx (left.length+1) p.after).binding p.leaf.address := by
  have pos := live.writer.position
  have kind : p.event.card.op = AssetTrace.kind o.action := pos.operation.2.1
  have other : p.event.card.op ≠ .transfer := by rw [kind]; exact supply
  have first := pos.first.issuance ok.receipt.native.selectors live.valid other live.writer.trail
  have last := pos.last.issuance ok.receipt.native.selectors live.valid other live.writer.trail
  obtain ⟨_,_,_,binding,_⟩ := pos.first.authorized.rechecked pos.last.authorized live.writer.trail
  rw [List.length_map] at first last binding
  exact ⟨first.1,first.2.1,last.2.1,kind ▸ first.2.2,binding⟩

end GrantWriter

open Lean in
run_elab do
  for name in #[
      `GrantWriter.locate,
      `GrantWriter.delegated,
      `GrantWriter.issuance] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

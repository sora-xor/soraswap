/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverFrames
import NativeC10Reserve

/-! Connect the signed request, service trace, private disclosure check and ledger execution. -/
namespace CoverState
open SoraSwap
open GuestCover (guest payment observation)
open GuestPrincipal (quantity)
open CoverPayment hiding packet capture scope
open CodeC10ReservePacket (capture Packet)
open CodeC10ReservePrivacy (permit screen)
open CodeC10ReserveFunding (check matchesSender)
open IdentifierSamples (profile)
open CodeC10Exposure (ops)
open StatePoint (commitment)
set_option Elab.async false
set_option maxRecDepth 1200
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 512

variable {s t : Ledger.State 2} {allow : Ledger.Admit 2}

def values : AssetValues.Values := [("amount",.quantity quantity)]

private theorem paidPacket {r : CodeC10Exposure.Run 2 CodeC10HostFrame.Word}
    {j : CodeC10GuestCalls.Invocation} {m : CodeC10PrincipalBatch.Policy}
    {root : StateRoot.Word} {ps : List StatePoint.Proof} {p : Packet}
    (request : CodeC10IntervalOutput.signed r = some (ticket,values))
    (commands : ops r = [payment.op])
    (recvd : capture j m (CodeC10PrincipalValue.context profile chain r.d.resolve)
      payment.op = some p)
    (positive : matchesSender profile chain r ticket 0 p = true)
    (verified : CodeC10ReserveStore.check
      (CodeC10PrincipalValue.context profile chain r.d.resolve)
      ticket p (1 : Fin 2) 7 root ps = true) :
    check profile chain j r m root ps = some p := by
  rw [check,request]
  change CodeC10ReserveFunding.inspect _ _ _ _ _ _ _ ticket _ (ops _) = _
  rw [commands]
  have op : payment.op = ⟨7,.transfer 0 1 quantity⟩ := rfl
  rw [op] at recvd ⊢
  simp [CodeC10ReserveFunding.inspect,values,guard,show 0 < quantity by decide,
    show (0 : Fin 2) ≠ 1 by decide,recvd,verified,positive]

theorem accepts (ok : Ledger.run allow s [payment.op] = some t) :
    check profile chain guest (run s allow) reading.policy (commitment db) proofs = some packet :=
  paidPacket (restoredFields ok) (ordered inventory observation ok) transferred signer rooted

theorem executed (ok : Ledger.run allow s [payment.op] = some t) :
    Ledger.run allow (run s allow).s (ops (run s allow)) =
      some (MultiSigner.ledger (run s allow).s (run s allow).xs) := by
  have same : ops (run s allow) = [payment.op] := ordered inventory observation ok
  rw [same]
  change Ledger.run allow s [payment.op] = some (MultiSigner.ledger s (steps allow))
  rw [postedLedger ok,ok]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem clean : screen profile chain modelCodecs ticket values packet shown = true := by
  decide +kernel

theorem disclosed (raw : SigningFiles.Bytes) (bs : SigningFiles.Bytes)
    (field : bs ∈ CodeC10ReservePrivacy.fields ticket packet) (contains : List.IsInfix bs raw) :
    screen profile chain modelCodecs ticket values packet raw = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact (CodeC10ReservePrivacy.screened.mp h).1 bs field raw (by simp) raw raw
    .literal (by simp) contains

theorem leaked :
    screen profile chain modelCodecs ticket values packet (shown ++ packet.destination) = false ∧
    screen profile chain modelCodecs ticket values packet
      (CodeC10ReserveStore.accountPath ticket ++ shown) = false := by
  exact ⟨disclosed _ packet.destination (by simp [CodeC10ReservePrivacy.fields])
      (List.suffix_append _ _).isInfix,
    disclosed _ (CodeC10ReserveStore.accountPath ticket)
      (by simp [CodeC10ReservePrivacy.fields]) (List.prefix_append _ _).isInfix⟩

theorem permitted (ok : Ledger.run allow s [payment.op] = some t) :
    permit profile chain guest (run s allow) [reading] (commitment db) proofs
      modelCodecs shown = true :=
  CodeC10ReservePrivacy.permitted.mpr ⟨reading,ticket,values,packet,rfl,restoredFields ok,
    accepts ok,CodeC10ReservePrivacy.screened.mp clean⟩

theorem result (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10ReserveFunding.Result compiled profile chain guest (run s allow) reading.policy db
      proofs ticket packet allow 0 1 7 quantity := by
  obtain ⟨src,dst,a,q,whole⟩ :=
    CodeC10ReserveFunding.result movePrograms fits safe (restoredFields ok) (accepts ok) (executed ok)
  have same : ops (run s allow) = [payment.op] := ordered inventory observation ok
  have op : payment.op = ⟨7,.transfer 0 1 quantity⟩ := rfl
  have eq := whole.bound.single.symm.trans same
  rw [op] at eq
  simp only [List.cons.injEq,Ledger.Op.mk.injEq,Ledger.Action.transfer.injEq] at eq
  obtain ⟨⟨rfl,rfl,rfl,rfl⟩,_⟩ := eq
  exact whole

theorem funded :
    CodeC10ReserveFunding.Result compiled profile chain guest (run opening authorize)
      reading.policy db proofs ticket packet authorize 0 1 7 quantity ∧
    permit profile chain guest (run opening authorize) [reading] (commitment db) proofs
      modelCodecs shown = true ∧
    CodeC10IntervalOutput.Protected profile chain guest (run opening authorize)
      [] ticket modelCodecs localCredentials [] [] ["amount"]
      (ClientEcho.utf8 "0") (ClientEcho.utf8 "K") shown :=
  ⟨result paid,permitted paid,protectedResponse paid⟩

theorem rejectsDisclosure (ok : Ledger.run allow s [payment.op] = some t) :
    permit profile chain guest (run s allow) [reading] (commitment db) proofs
      modelCodecs (shown ++ packet.destination) = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨m,tag,vs,p,one,posted,checkedPacket,privacy⟩ :=
    CodeC10ReservePrivacy.permitted.mp allowed
  cases (List.cons.inj one).1
  cases Option.some.inj ((restoredFields ok).symm.trans posted)
  cases Option.some.inj ((accepts ok).symm.trans checkedPacket)
  exact Bool.false_ne_true (leaked.1.symm.trans (CodeC10ReservePrivacy.screened.mpr privacy))

theorem rejectsUnposted (bad : Ledger.run allow s [payment.op] = none) :
    permit profile chain guest (run s allow) [reading] (commitment db) proofs
      modelCodecs shown = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨_,_,_,_,_,posted,_⟩ := CodeC10ReservePrivacy.permitted.mp allowed
  have empty : PostedHistory.posted (run s allow).s (run s allow).xs = [] := by
    change PostedHistory.posted s (steps allow) = []
    rw [history,bad]; rfl
  rw [CodeC10IntervalOutput.signed,empty] at posted
  contradiction

variable {tr : NativeC10Privacy.View 2}
open GuestChildren (env)
open GuestCover (seed)
open CodeC10PriceSchedule (production)
variable {codes : List Nat} {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
    {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
    {enc : NativeOwnerRules.Encoding} {layout : NativeScale.Layout 2}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {w : NativeProgram.Store} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing 2} {q : CodeC10HostQueue.State 2}

theorem publish (ok : Ledger.run allow s [payment.op] = some t)
    (valid : CodeC10Queue.Valid CodeC10HostQueue.change q.queued) (caller : 0 = i.caller.id)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names literals guest output.principals
      (run s allow) [host observation] tr = true) :
    NativeC10Reserve.release (commitment db) proofs profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr auditPlan = some shown := by
  obtain ⟨rows,prices,log,success⟩ := gateView ok valid gate
  have tags : [stamped.origin] = tr.host.rows.map CodeC10HostQueue.Effect.origin := by
    rw [rows]; rfl
  refine NativeC10Reserve.accepted.mpr
    ⟨_,_,(fromRetained ok).mpr ⟨⟨tags,caller⟩,gate⟩,exactOutput ok prices success,
      ?_⟩
  simp only [pair,auditPlan]
  exact permitted ok

/- Compare independently recorded runs. Agreement is required only on
the signing account, identity readers and two contract records. Guest
contexts, price readings, proof paths, authorization functions and
other stored data may differ. -/
section Agreement
open CodeC10ReserveFunding (Payment Result Ensures)
open CodeC10ReserveStore (accountPath assetPath)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open StatePoint (Store Proof)
open CodeC10GuestCalls (Invocation)
open CodeC10PrincipalBatch (Policy)
open AssetIntent (Ticket)
open MultiSigner (ledger)

variable {n : Nat} {f : IdSyntax.Profile} {d : UInt16} {u v : Run n Word} {tag : Ticket}
  {p p' : Packet} {j j' : Invocation} {policy policy' : Policy} {db₁ db₂ : Store}
  {ps ps' : List Proof} {src dst src' dst' : Fin n} {a q a' q' : Nat}

private theorem fixedAmount (h : CodeC10IntervalOutput.signed u = some (tag,[("amount",.quantity q)])) :
    AssetValues.decode tag.args tag.signature.params = some [("amount",.quantity q)] := by
  unfold CodeC10IntervalOutput.signed at h
  split at h
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,value,rfl,rfl⟩ := h
    exact value
  · contradiction

structure Agreement (tag : Ticket) (u v : Run n Word) (db₁ db₂ : Store) : Prop where
  user : (u.d.users tag.key).account = (v.d.users tag.key).account
  accounts : u.d.resolve.account = v.d.resolve.account
  assets : u.d.resolve.asset = v.d.resolve.asset
  destination : StatePoint.read db₁ (accountPath tag) = StatePoint.read db₂ (accountPath tag)
  settlement : StatePoint.read db₁ (assetPath tag) = StatePoint.read db₂ (assetPath tag)

theorem uniqueTransfer
    (left : Payment f d j u policy db₁ ps tag p src dst a q)
    (right : Payment f d j' v policy' db₂ ps' tag p' src' dst' a' q')
    (same : Agreement tag u v db₁ db₂) :
    src = src' ∧ dst = dst' ∧ a = a' ∧ q = q' ∧ ops u = ops v := by
  have quantity := (fixedAmount left.amount).symm.trans (fixedAmount right.amount)
  cases quantity
  have owner := left.actor
  rw [same.accounts,same.user,right.actor] at owner
  cases owner
  obtain ⟨target,coin,recipient,account,settlement,asset⟩ := left.store.typed
  obtain ⟨other,unit,recipient',account',settlement',asset'⟩ := right.store.typed
  rw [same.destination] at recipient
  rw [same.settlement] at settlement
  cases recipient.symm.trans recipient'
  cases settlement.symm.trans settlement'
  simp only [CodeC10PrincipalValue.context] at account account' asset asset'
  rw [same.accounts,account'] at account
  rw [same.assets,asset'] at asset
  cases account
  cases asset
  exact ⟨rfl,rfl,rfl,rfl,left.single.trans right.single.symm⟩

private theorem sameLedger {auth auth' : Ledger.Admit n} {x y z : Ledger.State n}
    (left : Ensures auth x y src dst a q) (right : Ensures auth' x z src dst a q) :
    y = z := by
  have policyEq : y.policy = z.policy :=
    funext fun c => (left.policies c).trans (right.policies c).symm
  have supplyEq : y.supply = z.supply :=
    funext fun c => (left.supply c).trans (right.supply c).symm
  have balanceEq : y.balance = z.balance :=
    funext fun c => funext fun i => (left.balances i c).trans (right.balances i c).symm
  cases y
  cases z
  apply (Ledger.State.mk.injEq ..).mpr
  exact ⟨policyEq,supplyEq,balanceEq⟩

theorem uniqueResult {auth auth' : Ledger.Admit n}
    (left : Result compiled f d j u policy db₁ ps tag p auth src dst a q)
    (right : Result compiled f d j' v policy' db₂ ps' tag p' auth' src' dst' a' q')
    (same : Agreement tag u v db₁ db₂) (initial : u.s = v.s) :
    ops u = ops v ∧ ledger u.s u.xs = ledger v.s v.xs := by
  obtain ⟨rfl,rfl,rfl,rfl,one⟩ := uniqueTransfer left.bound right.bound same
  have yes := left.guarantees
  rw [initial] at yes
  rw [initial]
  exact ⟨one,sameLedger yes right.guarantees⟩

/-- A second receipt for the test ticket cannot choose a different
payment or closing ledger by changing its guest or private witnesses. -/
theorem fixedPayment {auth : Ledger.Admit 2} {x y : Fin 2}
    {other : Run 2 Word} {key : Packet}
    (otherResult : Result compiled profile chain j other policy db₂ ps ticket key auth x y a q)
    (same : Agreement ticket (run opening authorize) other db db₂)
    (start : opening = other.s) :
    ops other = [payment.op] ∧ ledger other.s other.xs = closing := by
  obtain ⟨h,final⟩ := uniqueResult funded.1 otherResult same start
  exact ⟨h.symm.trans (ordered inventory observation paid),final.symm.trans (postedLedger paid)⟩

end Agreement

open Lean in
run_elab do
  for name in #[`CoverState.accepts, `CoverState.executed, `CoverState.clean, `CoverState.leaked,
      `CoverState.result, `CoverState.funded, `CoverState.rejectsDisclosure,
      `CoverState.rejectsUnposted, `CoverState.publish, `CoverState.uniqueTransfer,
      `CoverState.uniqueResult, `CoverState.fixedPayment] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end CoverState

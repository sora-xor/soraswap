/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverLaunch

/-! Replay the signed browser delivery and the posted reserve payment.
The host admission function and opening ledger are arbitrary. -/
namespace CoverPayment
open SoraSwap
open SignedExample (pk sha)
open GuestCover (seed guest payment)
open IdentifierSamples (profile)
open CodeC10ArgumentSelection (authorize candidate agree select start)
open CodeC10ArgumentBrowser (prepare launch unpack)
open SignerTimeline (Population Event)
open PostedHistory (posted batch)
open MultiSigner (events ledger)
open Ledger (State Admit)

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

def users : Population :=
  ⟨SignedExample.blake,fun _ => SignedExample.sk,fun _ => pk,fun _ => sha,
    fun _ => BodyCodec.encode,fun _ => BodyCodec.decode⟩
def sent : Event users := .send 0 (.browser delivery)

def steps (allow : Admit 2) : List (MultiSigner.Step users 2) :=
  [.observe sent,.invoke (invoke allow)]

variable {allow : Admit 2} {s t : State 2}

theorem release (allow : Admit 2) : events (steps allow) = [sent] := rfl

theorem history (s : State 2) (allow : Admit 2) :
    posted s (steps allow) = if (Ledger.run allow s [payment.op]).isSome
      then [batch (invoke allow)] else [] := by
  change (EffectAudit.batches s [.invoke (invoke allow)]).map batch = _
  rw [EffectAudit.batches]
  rw [show (invoke allow).inv.auth = allow from rfl,show (invoke allow).inv.ops = [payment.op] from rfl]
  cases Ledger.run allow s [payment.op] <;> rfl

private theorem authorizedBytes {d : BrowserSubmission.Delivery BrowserExample.context}
    {j : CodeC10GuestCalls.Invocation}
    (ready : prepare profile chain directory 0 d seed = some j) :
    authorize profile chain directory 0 seed d = some d.exchange.localPayload := by
  simp only [prepare,bind,Option.bind_eq_some_iff] at ready
  obtain ⟨t,ok,_,names,_,checked,_⟩ := ready
  simp only [authorize,ok,bind,Option.bind_some,names,checked]
  rfl

theorem authorized : authorize profile chain directory 0 seed delivery = some payload :=
  authorizedBytes prepared

private theorem picked (d : BrowserSubmission.Delivery (users.context 0)) :
    candidate profile chain directory 0 d.sent.req seed (.send 0 (.browser d)) =
      some (authorize profile chain directory 0 seed d) := by
  simp [candidate]

private theorem singleton {b : PostedHistory.Batch 2} {e : Event users}
    {req : CanonicalRequest.Request} {bs : List UInt8}
    (tag : b.tag = some (0,req))
    (hit : candidate profile chain directory 0 req seed e = some (some bs)) :
    select profile chain directory seed [b] [e] = some bs := by
  simp only [select,tag,bind,Option.bind_some,List.filterMap_cons,hit]
  rfl

theorem selected (allow : Admit 2) :
    select profile chain directory seed [batch (invoke allow)] [sent] = some payload :=
  singleton (req := delivery.sent.req) rfl ((picked delivery).trans (congrArg some authorized))

private theorem selectedCall {s : State 2} {xs : List (MultiSigner.Step users 2)}
    {bs : List UInt8} {c : CallFrame.Call} {j : CodeC10GuestCalls.Invocation}
    (sel : select profile chain directory seed (posted s xs) (events xs) = some bs)
    (read : unpack bs = some c) (launched : launch seed c.arguments = some j) :
    start profile chain directory seed s xs = some j := by
  rw [start,sel]
  simp only [bind,Option.bind_some,read,launched]

theorem launched (ok : Ledger.run allow s [payment.op] = some t) :
    start profile chain directory seed s (steps allow) = some guest := by
  apply selectedCall (bs := payload) _ exposed GuestCover.launched
  rw [history,release,ok,Option.isSome_some,ite_eq_left rfl]
  exact selected allow

theorem declined (bad : Ledger.run allow s [payment.op] = none) :
    start profile chain directory seed s (steps allow) = none ∧ ledger s (steps allow) = s := by
  constructor
  · rw [start,history,bad]
    rfl
  · change (Ledger.run allow s [payment.op]).getD s = s
    rw [bad]; rfl

end CoverPayment

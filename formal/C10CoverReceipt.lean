/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverTrace
import C10CoverSignatures
import C10CoverBalances

/-! The signed journal, launch, charge and receipt use one transfer.
The native observation is a separate input at this layer. -/
namespace CoverPayment
open SoraSwap
open GuestCover (seed guest ctx visit mask event payment reader settings atTransfer)
open GuestChildren (env)
open IdentifierSamples (profile)
open Ledger (State Admit)
open NativeC10ChildReceipt (Transcript Pair)
open CodeC10ChildJournal (Observation)
open CodeC10HostQueue (Input)
open CodeC10GuestQueue (reads requests)
open CodeC10Exposure (ops)
open CodeC10PriceDebit (Payment Reading)

set_option maxRecDepth 6000
set_option Elab.async false
set_option maxHeartbeats 1100000

def reading : Reading := ⟨mask,185⟩
def charge : Payment := ⟨185,⟨180,180⟩⟩

variable {s t : State 2} {allow : Admit 2} {e : Observation}

private theorem scanOne {a : CodeC10PrincipalTree.Visit} {j : CodeC10GuestCalls.Invocation}
    (item : Input 2) {g : CodeC10Guest.State}
    (visits : CodeC10PrincipalTree.collect 1 j [] = some [a])
    (cut : CodeC10DeliveryPacket.state a.guest a.event.cut = some g) :
    CodeC10PrincipalBatch.scan ctx 1 j [] [mask] [item] =
      some [CodeC10PrincipalFrame.settings ctx (CodeC10PrincipalBatch.frame a mask g)
        a.window item.origin] := by
  simp only [CodeC10PrincipalBatch.scan,visits,Option.bind_some,List.map_cons,List.map_nil,
    CodeC10PrincipalBatch.prepare,CodeC10PrincipalBatch.atCut,cut,Option.map_some]
  rfl

theorem scanned (e : Observation) :
    CodeC10PrincipalBatch.scan ctx 1 guest [] [mask] [host e] = some [settings reader] :=
  scanOne _ GuestCover.journal.2 GuestCover.cut

theorem requestedOp (kind : e.card.op = .transfer) :
    requests [host e] [payment.op] = [payment] := by
  simp only [requests,List.zipWith_cons_cons,List.zipWith_nil_left,CodeC10HostFrame.expected,
    CodeC10Exposure.domain,CodeC10Events.service,host,kind]
  rfl

private theorem checked {j : CodeC10GuestCalls.Invocation} {xs : List (Input 2)}
    {ds : List (CodeC10GuestQueue.Settings 2)} {os : List (Ledger.Op 2)}
    {ps : List CodeC10GuestTree.Principal} {ws : List CodeC10GuestQueue.Window}
    (windows : CodeC10GuestJournal.windows ps = ws)
    (scan : CodeC10PrincipalBatch.scan ctx 1 j [] [mask] xs = some ds)
    (req : reads ws ds = some (requests xs os)) :
    CodeC10PrincipalLedger.verify ctx 1 j [] [mask] xs ps os = some ds := by
  simp only [CodeC10PrincipalLedger.verify,scan,bind,Option.bind_some,windows,req,guard,↓reduceIte]
  rfl

private theorem frame (j : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence) :
    CodeC10GuestJournal.windows [⟨[],CodeC10GuestCalls.place j v⟩] =
      [CodeC10PrincipalTree.Visit.window ⟨j,v⟩] := rfl

private theorem certify (kind : e.card.op = .transfer) :
    CodeC10PrincipalLedger.verify ctx 1 guest [] [mask] [host e] output.principals [payment.op] =
      some [settings reader] :=
  checked (j := guest) (xs := [host e]) (ds := [settings reader]) (os := [payment.op])
    (ps := output.principals) (ws := [event.window]) (frame guest visit) (scanned e) (GuestCover.decoded.trans (congrArg some (requestedOp kind).symm))

theorem principal (kind : e.card.op = .transfer) (m : WriterAmounts.Model 2)
    (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10PrincipalReceipt.scan profile chain 1 [mask] (trace s allow m) [host e] pair =
      some [settings reader] := by
  simp only [NativeC10PrincipalReceipt.scan]
  rw [ordered m e ok]
  exact certify kind

private theorem promote (r : Transcript 2) (xs : List (Input 2)) (x : Pair)
    (passed : NativeC10ReturnReceipt.restricted profile env 1 [] [] [] (some x) = some (x,[]))
    (scan : NativeC10PrincipalReceipt.scan profile chain 1 [mask] r xs x = some [settings reader])
    (context : CodeC10PrincipalValue.context profile chain (r.record xs).d.resolve = ctx)
    (price : CodeC10PriceReceipt.verify ctx env 1 x.1 x.2.children [] [] [] [reading] =
      some [charge]) :
    NativeC10PriceReceipt.verify profile env 1 [] [] [] [reading] chain r xs (some x) =
      some ((x,[]),[charge]) := by
  have masks : [reading].map Reading.policy = [mask] := rfl
  simp only [NativeC10PriceReceipt.verify,masks,NativeC10PrincipalReceipt.verify,passed,
    bind,Option.bind_some,pure,scan,context,price]

theorem priced (kind : e.card.op = .transfer) (m : WriterAmounts.Model 2)
    (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10PriceReceipt.verify profile env 1 [] [] [] [reading] chain (trace s allow m) [host e]
      (some pair) = some ((pair,[]),[charge]) :=
  promote _ _ pair delivered (principal kind m ok) rfl GuestCover.funded

end CoverPayment

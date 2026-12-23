/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletExample
import NativeStatementTicket
import SoraSwap.StatementPermitExamples

/-!
Attach a signed local reader to the synthetic reserve in NativeWalletExample.
The opening, snapshot and context identifiers are synthetic. This example
uses the request audit and the exact two-plan wallet view from that fixture.
-/
namespace SoraSwap.NativeStatementExample
open NativeStatementTicket (Base Ticket describe spent)
open StatementAuthorityExamples (word claim attempt wrongScope)
open StatementPermitExamples (otherChannel early)
open StatementOutput (Reply output)
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePolicyExample (opening)
open NativeWalletExample (Results Denied one)
open NativeEdInlineExample (Four four)
open NativePrivateExample (log inspection)
open SignedFunding (start root)
open SignedExample (sk pk)
open AssetBindings (all)

set_option maxRecDepth 8192

def base : Base := ⟨SignedExample.network.bytes,369,word 1,word 2,word 5⟩
def ticket : Ticket := ⟨⟨NativeFunding.payer,pk⟩,word 3,word 4,100,200⟩
def swapped : Ticket :=
  {ticket with target := ⟨{NativeFunding.payer with scope := .dataspace ⟨0⟩},pk⟩}
def attempts := [otherChannel,early,attempt,attempt]

theorem described : describe base ticket = claim ∧
    describe base swapped = {claim with scope := some 0} :=
  ⟨rfl,rfl⟩

theorem network : base.network = NativeIntent.Reserve.request.network := by
  have eq : NativeOwnerDelivery.delivery.sent.net = SignedExample.network :=
    Option.some.inj (NativeOwnerDelivery.delivery.sent.network_ok.symm.trans
      (RequestSigning.network_iff.mpr rfl))
  simp only [base,NativeIntent.Reserve.request,NativeOwnerPayment.accepted,
    SignedCalls.Sent.req,RequestSigning.Projection.request,eq]

private theorem same : [ticket].map (describe base) = [claim].map id := rfl

theorem consumed : spent base [ticket] [] attempts = [word 4] := by
  rw [spent,StatementOutput.publicSpent same,attempts,StatementPermitExamples.sequence]

theorem replies (read : Ticket → Reply) :
    output (describe base) read [ticket] [] attempts = [none,none,read ticket,none] := by
  have equal : output (describe base) read [ticket] [] attempts =
      output id (fun _ => read ticket) [claim] [] attempts := by
    apply (StatementOutput.observable same).mpr
    intro _ _ _ _ _ _ first _
    rw [List.mem_singleton.mp first.member]
  rw [equal,output,attempts,StatementPermitExamples.sequence]
  rfl

theorem replay (read : Ticket → Reply) :
    output (describe base) read [ticket] (spent base [ticket] [] attempts) [attempt] = [none] := by
  have blocked : StatementPermit.authorize (describe base) [ticket] [word 4] attempt = none :=
    StatementPermit.blocked List.mem_cons_self
  rw [consumed,output,StatementPermit.run,blocked]
  rfl

theorem scopeSwap (read : Ticket → Reply) :
    output (describe base) read [swapped] [] [attempt] = [none] ∧
    spent base [swapped] [] [attempt] = [] := by
  have off : StatementPermit.authorize (describe base) [swapped] [] attempt = none := by
    have hit : StatementPermit.matching (describe base) [swapped] attempt.request.nonce =
        [swapped] := rfl
    simp only [StatementPermit.authorize,hit,described.2,wrongScope,
      List.not_mem_nil,Bool.false_eq_true,ite_false]
  simp only [output,spent,StatementPermit.run,off]
  exact ⟨rfl,rfl⟩

variable {d : NativeSeries.Settings 2} {result : Option (List NativeCompact.Record)}

def Reader (d : NativeSeries.Settings 2) (result : Option (List NativeCompact.Record))
    (reply : Reply) : Prop :=
  let read := fun t : Ticket => NativeWalletSelection.view d [main,idle] t.target result
  let used := spent base [ticket] [] attempts
  output (describe base) read [ticket] [] attempts = [none,none,reply,none] ∧
  used = [word 4] ∧ output (describe base) read [ticket] used [attempt] = [none] ∧
  output (describe base) read [swapped] [] [attempt] = [none] ∧
  spent base [swapped] [] [attempt] = []

theorem reader {reply : Reply}
    (visible : NativeWalletSelection.view d [main,idle] ticket.target result = reply) :
    Reader d result reply := by
  rw [← visible]
  exact ⟨replies _,consumed,replay _,scopeSwap _⟩

theorem released (ok : Results d result) : Reader d result (some one) :=
  reader ok.2.1

/-- A valid reader request still consumes its nonce if inspection withholds the wallet. -/
theorem refused (bad : Denied d result) : Reader d result none :=
  reader (bad.1 ticket.target).1

def Example (entries : List AssetAccess.Entry) (table : List AssetPath.Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let publish := NativeRequest.release table all d [main,idle] start opening bs
    let proof := NativeWalletPortfolio.Accounted entries table all d [main,idle] start opening bs z [out]
    base.network = (fund e k v h z).scope.network ∧ base.chain = d.chain ∧
    (∀ lf, let xs := log sk lf
           proof xs (inspection true) ∧ Reader d (publish xs (inspection true)) (some one) ∧
           Reader d (publish xs (inspection false)) none ∧
           ∀ cut, Reader d (publish xs (NativeEdFileExample.echo cut)) none) ∧
    Four fun text =>
      let xs := NativeInlineExample.log
      let a := NativeInlineExample.inspection text (ClientEcho.utf8 "ok")
      proof xs a ∧ Reader d (publish xs a) (some one) ∧
      Reader d (publish xs (NativeInlineExample.inspection text sk.val)) none

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    (prior : NativeWalletExample.Example entries table) : Example entries table := by
  obtain ⟨e,mem,name,out,each⟩ := prior
  refine ⟨e,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,good⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨files,inline⟩ := good v' h' pad
  refine ⟨?_,rfl,?_,four.mpr ?_⟩
  · simp only [fund,network]
  · intro lf
    obtain ⟨proof,ok,off,echo⟩ := files lf
    exact ⟨proof,released ok,refused off,fun cut => refused (echo cut)⟩
  intro text spelling
  obtain ⟨proof,ok,echo⟩ := four.mp inline text spelling
  exact ⟨proof,released ok,refused echo⟩

end SoraSwap.NativeStatementExample

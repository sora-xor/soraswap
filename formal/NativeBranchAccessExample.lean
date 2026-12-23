/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchAccess
import NativeBranchStreamExample
import NativeStatementExample

/-! Same synthetic reserve, public RFC 8032 test key and snapshot as the
detailed statement example. Only the signed audience changes. -/
namespace SoraSwap.NativeBranchAccessExample
open NativeBranchAccess (Readers replies aggregate)
open NativeStatementExample (base ticket)
open NativeStatementTicket (Base Ticket describe spent)
open StatementAuthorityExamples (word attempt claim)
open StatementAuthority (Attempt accepts)
open StatementPermit (run advance authorize)
open SourceStatement (Statement)
open NativePortfolioExample (main idle)
open NativeSeriesExample (settings)
open NativePolicyExample (opening pay rows)
open NativeFunding (payer vault)
open NativeSourceReview (evidence)
open NativeSourceExample (d)
open NativeDirectory.Reserve (window)
open NativeOwnerPayment (history)
open NativeOwnerDelivery (delivery)
open NativeIntent.Reserve (request)
open NativeSharedExample (budget)
open NativeBranchStream (log)
open NativeScaleExamples (m)
open SignedFunding (start root unit)
open AssetAccess (Entry)
open AssetPath (Rule)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option maxHeartbeats 4000000

def readers : Readers := ⟨word 8,word 2,by decide⟩
def totals : Base := {base with audience := readers.totals}
def retarget : Attempt := {attempt with context := {attempt.context with audience := readers.totals}}
def signature := "XFfiIIIxiy54pkJZ/mXR2/d8ixGPgIoaTmhSaULgoApdybnJSEEjiOji6Do6gOim3N2EfeGslLCj7WyqBEIZAA=="
def signed : Attempt := {retarget with request := {retarget.request with signature}}

theorem accepted : accepts (describe totals ticket) signed = true := by
  change accepts {claim with audience := word 8} signed = true
  refine StatementAuthority.accepts_iff.mpr ⟨rfl,rfl,rfl,by decide,by decide,
    (StatementAuthority.accepts_iff.mp StatementAuthorityExamples.accepted).publicKey,?_⟩
  apply EdDelivery.verify_iff.mp
  decide +kernel

theorem changed : accepts (describe totals ticket) retarget = false := by
  rw [Bool.eq_false_iff]
  intro ok
  have check := EdDelivery.verify_iff.mpr (StatementAuthority.accepts_iff.mp ok).signed
  have bad : EdDelivery.verify EdVectors.public1 (StatementMessage.encode {claim with audience := word 8})
      StatementAuthorityExamples.signature = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans check)

def attempts := [attempt,retarget,signed,signed]

theorem sequence (read : Ticket → Option Statement) :
    replies totals [ticket] [] attempts read = [none,none,read ticket,none] ∧
    spent totals [ticket] [] attempts = [word 4] := by
  have denied (r : Attempt) (bad : accepts (describe totals ticket) r = false) :
      authorize (describe totals) [ticket] [] r = none := by
    cases hit : authorize (describe totals) [ticket] [] r with
    | none => rfl
    | some t =>
      have grant := StatementPermit.authorize_iff.mp hit
      obtain rfl := List.mem_singleton.mp grant.member
      exact False.elim (Bool.false_ne_true (bad.symm.trans
        (StatementAuthority.accepts_iff.mpr grant.authorized)))
  have detail := denied attempt (by decide +kernel)
  have approved : authorize (describe totals) [ticket] [] signed = some ticket :=
    StatementPermit.authorize_iff.mpr
      ⟨by simp,rfl,StatementAuthority.accepts_iff.mp accepted⟩
  have block : authorize (describe totals) [ticket] [signed.request.nonce] signed = none :=
    StatementPermit.blocked List.mem_cons_self
  simp only [replies,spent,attempts,run,detail,denied retarget changed,approved,block,
    advance,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨rfl,rfl⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out z,
    NativeRestart.Chain opening [pay] rows z ∧
    z.numeric.ledger.bal payer = none ∧ z.numeric.ledger.bal vault = some unit ∧
    ∀ k v h pad,
      let win := window k v h
      let env := evidence entries table fs (d e) NativeReview.Reserve.word win (fun _ => none)
      let xs := history e delivery
      let cfg := settings v h pad
      let read := aggregate cfg [main,idle] (SiteCandidates.forget env)
        [(0,request)] (log out) opening.numeric.ledger
      NativeBranchProof.Result (d e) win env start xs m opening z out [budget unit] [] [] ∧
      replies totals [ticket] [] attempts read = [none,none,some ⟨⟨unit,0⟩,0⟩,none] ∧
      spent totals [ticket] [] attempts = [word 4] ∧
      aggregate cfg [main,main] (SiteCandidates.forget env)
        [(0,request)] (log out) opening.numeric.ledger ticket = none ∧
      SharedSafety.Protected xs 0

theorem verified {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (previous : NativeBranchStreamExample.Example entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,name,out,z,chain,payerEq,vaultEq,_,cases⟩ := previous
  refine ⟨e,mem,name,out,z,chain,payerEq,vaultEq,?_⟩
  intro k v h pad win env xs cfg read
  obtain ⟨valid,_,_,_,_,_,paid,_,_,_,secure⟩ := cases k v h
  refine ⟨valid,?_,(sequence read).2,?_,secure⟩
  · have selected : NativeWalletSelection.select cfg [main,idle] ticket.target = some main := by
      rfl
    rw [(sequence read).1]
    have ok : read ticket = some ⟨⟨unit,0⟩,0⟩ := by
      unfold read aggregate
      rw [selected,Option.bind_some]
      exact paid
    rw [ok]
  · have denied : NativeWalletSelection.select cfg [main,main] ticket.target = none := by
      rfl
    rw [aggregate,denied]; rfl

end SoraSwap.NativeBranchAccessExample


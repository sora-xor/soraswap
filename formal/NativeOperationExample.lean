/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetBindings
import SoraSwap.NumericControls
import SoraSwap.RecordDisclosure
import NativeOperationReadings
import NativeRequestExample

/-! The actual reserve ticket, first ABI parameter, forwarded helper
operand, journal row and verified transfer agree on a single unit. -/
namespace SoraSwap.NativeOperationExample
open NativeSignedOperations (Report)
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open NativePolicyExample (opening)
open NativeIntent.Reserve (ticket resolver approval)
open NativeReview.Reserve (word leg)
open NativeOperation (Receipt)
open NativePrivateRelease (Inspection)
open NativeFunding (transfer)
open NativeScaleExamples (m)
open PermitFunding (people payment)
open SignedFunding (start output unit root)
open NativeEdInlineExample (Four four)
open SignedExample (sk)
open NativePrivateExample (log inspection)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetBindings (all)

variable {entries : List Entry} {table : List Rule} {e : Entry}
  {k : CoverExecution.Controls 2} {z : NativeProgram.Store}
  {v v' : AssetIntent.Ticket → SwapIntent.Venue 2}
  {h h' : AssetIntent.Ticket → N3xIntent.Snapshot 2} {pad : NativeFinite.Defaults}
  {out : NativeCompact.Record} {xs : List (PrivateHistory.Observation people)} {a : Inspection}

def Amount :=
  ∃ vs line binding, ApprovalSites.Line all word resolver NativeOwnerDelivery.account
      approval vs 0 line leg binding payment ∧
    AssetOperands.FromAuthority binding "source" ∧
    (∃ index, resolver.account NativeOwnerDelivery.account = some index ∧
      ("source",.account index) ∈ AssetOperands.fields payment ∧
      NativeOperation.slotKey transfer "source" = some (m.key payment.asset index)) ∧
    AssetOperands.Link ticket.signature binding "amount" "amount" ∧
    OperandEvidence.Evidence resolver ticket vs "amount" (.quantity unit) 0 (.quantity unit) ∧
    ticket.args.lookup "amount" = some "1" ∧
    (ArgumentOperands.canonical ticket).lookup "amount" = some "1" ∧
    ArgumentHash.text (ArgumentObject.bytes ticket.args) = SignedExample.argumentDigest ∧
    NumericRecord.Packet vs 0 (.quantity unit) .quantity NumericControls.reserve ∧
    (∃ raw, RecordBinding.Record ticket vs raw ∧ raw.length = 181 ∧
      (∀ p chain, MixedRecord.build p chain ticket.signature.params vs = some (some raw)) ∧
      RecordDisclosure.lookup ticket.signature.params raw "amount" = some "1" ∧
      (EntryRecord.restore raw).2[0]? = some (NumericFrame.envelope NumericControls.reserve)) ∧
    AssetInstruction.Amount.get vs (.param "amount") = some unit

set_option maxRecDepth 8192 in
theorem amount (proof : Receipt table all (settings v' h' pad) [main,idle] start
    [fund e k v h z] xs [out] 0 [] transfer [] e payment start output) : Amount := by
  obtain ⟨l,x,r,first,last,t,key,req,j,delivery,sig,prior,b,later,ap,vs,line,site,binding,
    blocks,_,_,_,_,rank,_,_,_,listed,_,meaning,_,_,_,_,_,_,_,_,_,_,_,digested,records,_⟩ := proof.signed
  obtain ⟨rfl,rfl,rfl⟩ := NativeFundingExample.singleton blocks
  change ap ∈ [approval] at listed
  obtain rfl := List.mem_singleton.mp listed
  have zero : first.length = 0 := (Nat.add_eq_zero_iff.mp rank).2
  rw [zero] at meaning
  have same : leg = site := Option.some.inj meaning.position
  subst site
  have path : (AssetBinding.bind all leg).bind
      (fun b => AssetOperands.reference ticket.signature b "amount") = some "amount" := by
    decide +kernel
  have bound : AssetBinding.bind all leg = some binding := meaning.binding
  have payer : (AssetBinding.bind all leg).map
      (fun b => AssetOperands.rootAuthority b "source") = some true := by decide +kernel
  rw [bound,Option.map_some] at payer
  have root := AssetOperands.rootAuthority_iff.mp (Option.some.inj payer)
  have assigned := NativeOperation.rootAccounts m NativeIntent.Reserve.valid.authority
    meaning.source.matched proof.native
  have sourceSlot : ("source",AssetABI.Kind.account) ∈ AssetOperands.slots binding.write.kind := by
    rw [meaning.source.matched.kind]
    decide
  have paid := assigned "source" sourceSlot root
  rw [bound,Option.bind_some] at path
  have link := AssetOperands.reference_iff.mp path
  obtain ⟨i,value,source,_⟩ := meaning.source.unique "amount" (.quantity unit)
    (by change ("amount",AssetOperands.Operand.quantity (n := 2) unit) ∈ AssetOperands.fields payment
        simp [AssetOperands.fields,payment]) "amount" link
  have index := source.key
  change ["amount"][i]? = some "amount" at index
  have eq : i = 0 := by
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp index
    simp at h
    exact h
  subst i
  obtain ⟨rfl,_,_,_,getter⟩ := source.quantity
  have lookup : (ArgumentOperands.canonical ticket).lookup "amount" = some "1" :=
    digested.fields "amount"
  obtain ⟨x,packet⟩ := digested.numbers.numericAt 0 "amount" _ source.entry .quantity rfl
  have same := NumericScalar.unique packet.valid NumericControls.funded.1
    (packet.decoded.trans NumericControls.funded.2.1.symm)
  subst x
  obtain ⟨raw,record⟩ := records.numeric rfl (by decide +kernel)
  obtain ⟨_,y,observed,row⟩ := record.atIndex _ _ _ source.entry
  have samePacket := NumericScalar.unique observed.valid packet.valid
    (observed.decoded.trans packet.decoded.symm)
  subst y
  have allValues : vs = [("amount",.quantity unit)] := by
    have fixed : AssetValues.decode (ArgumentOperands.canonical ticket) ticket.signature.params =
        some [("amount",.quantity unit)] := by decide +kernel
    exact Option.some.inj (digested.typed.symm.trans fixed)
  have len : raw.length = 181 := by
    have out := record.encoded.generated
    rw [allValues] at out
    have measured : (RecordData.output approval.ticket.signature.params
        [("amount",AssetValues.Value.quantity unit)]).map List.length = some 181 := by decide +kernel
    rw [out,Option.map_some] at measured
    exact Option.some.inj measured
  exact ⟨vs,line,binding,meaning,root,paid,link,source,rfl,lookup,by decide +kernel,packet,
    ⟨raw,record,len,fun p chain => MixedRecord.numeric p chain record.encoded,
      (RecordDisclosure.disclosed digested record).1 "amount",row⟩,getter⟩

open NativeOperationReadings (stream read balance Readings)
open NativeFunding (payer vault initial)

/-- A holder of the record can recover both balances including absent
    rows. A transfer never queries total supply in this example. -/
def Recoverable (out : NativeCompact.Record) :=
  balance out 0 payer = some (some unit) ∧ balance out 0 vault = some none ∧
  balance out 1 payer = some none ∧ balance out 1 vault = some (some unit) ∧
  (read out 0).map (·.supply) = some [] ∧ (read out 1).map (·.supply) = some [] ∧
  read out 2 = none

theorem recovered (shape : events [out] = [transfer])
    (posted : NativeOperationReadings.Chain opening.numeric.ledger [out] z.numeric.ledger) :
    Recoverable out := by
  have one : stream out = [transfer] := by
    rw [NativeOperationReadings.events_cons] at shape
    change stream out ++ [] = _ at shape
    rwa [List.append_nil] at shape
  cases posted with
  | cons record _ =>
    have known : NativeReadSet.take (stream out) initial = out.opening := record.opening
    rw [one] at known
    simp only [Recoverable,balance,NativeOperationReadings.read,one,← known]
    decide +kernel

def Settled (entries : List Entry) (table : List Rule) (e : Entry) (k : CoverExecution.Controls 2)
    (v : AssetIntent.Ticket → SwapIntent.Venue 2) (h : AssetIntent.Ticket → N3xIntent.Snapshot 2)
    (d : NativeSeries.Settings 2) (z : NativeProgram.Store) (out : NativeCompact.Record)
    (xs : List (PrivateHistory.Observation people)) (a : Inspection) :=
  let bs := [fund e k v h z]
  Report entries table all d [main,idle] start opening bs z [out] xs a ∧
    Receipt table all d [main,idle] start bs xs [out] 0 [] transfer [] e payment start output ∧
    NativeOperationStates.Applied d start opening bs z [] transfer [] start output
      opening.numeric.ledger z.numeric.ledger ∧
    Readings table all d [main,idle] start opening bs z [out] xs ∧ Recoverable out ∧
    Amount ∧ (∀ c, NativeOperationAmounts.Reconciled d opening z [] transfer [] start output c) ∧
    output.balance 7 0 = 0 ∧ output.balance 7 1 = unit ∧ output.supply 7 = unit

set_option maxRecDepth 8192 in
theorem settled (abi : AssetABI.Complete entries AssetSignatures.all)
    (cert : AssetBinding.Complete table AssetSignatures.all all)
    (seen : NativePrivateHistory.Linked EdPublic.derive [fund e k v h z] xs)
    (movement : events [out] = [transfer])
    (ok : NativeRequest.Report entries table all (settings v' h' pad) [main,idle]
      start opening [fund e k v h z] z [out] xs a) :
    Settled entries table e k v h (settings v' h' pad) z out xs a := by
  have report := NativeSignedOperations.strengthen abi cert seen (fun _ => rfl)
    NativeFunding.matches_initial ok
  have row : (PostedLeg.log start (NativeSeries.steps [fund e k v h z]))[0]? =
      some (e,payment) := rfl
  obtain ⟨pre,post,u,y,proof⟩ := report.journal _ _ _ row
  have cut := proof.event.cut
  rw [movement] at cut
  obtain ⟨rfl,_,rfl⟩ := NativeFundingExample.singleton cut
  have initial : some start = some u := proof.frames.before
  have final : some output = some y := proof.frames.after
  cases initial
  cases final
  obtain ⟨l,r,applied⟩ := report.states.posted _ _ _ _ _ _ _ _ proof
  have begins : Except.ok opening.numeric.ledger = (Except.ok l : Except Iroha.Err _) :=
    applied.before.prior
  have ends : Except.ok r = (Except.ok z.numeric.ledger : Except Iroha.Err _) :=
    applied.after.remaining
  cases begins
  cases ends
  have publicRead := NativeOperationReadings.visible seen (fun _ => rfl) report
  exact ⟨report,proof,applied,publicRead,recovered movement publicRead.records,amount proof,
    report.cells _ _ _ _ _ _ _ _ proof,rfl,rfl,rfl⟩

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let paid := Settled entries table e k v h (settings v' h' pad) z out
    (∀ lf, paid (log sk lf) (inspection true)) ∧
      Four fun text => paid NativeInlineExample.log
        (NativeInlineExample.inspection text (ClientEcho.utf8 "ok"))

theorem verified (abi : AssetABI.Complete entries AssetSignatures.all)
    (cert : AssetBinding.Complete table AssetSignatures.all all)
    (prior : NativeRequestExample.Example entries table all) :
    Example entries table := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,good⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨movement,_,files,inline⟩ := good v' h' pad
  constructor
  · intro lf
    exact settled abi cert (NativeEdExample.linked lf e k v h z) movement (files lf).1
  · apply four.mpr
    intro text spelling
    exact settled abi cert (NativeEdInlineExample.linked e k v h z) movement
      ((four.mp inline) text spelling).1

end SoraSwap.NativeOperationExample

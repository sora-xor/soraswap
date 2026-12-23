/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStatementReader
import NativeWalletExample
import SoraSwap.StatementPermitExamples
import SoraSwap.AssetPermitQuotes

/-!
An enrolled wallet with no intervals or movements. The actual image
capture is still checked. Neither a denial nor a failed capture can be
presented to the reader as an authorized empty statement.
-/
namespace SoraSwap.NativeStatementIdle
open NativeStatementReader (Review Ready read replies)
open NativeStatementTicket (Ticket describe spent)
open NativeSeriesExample (settings)
open NativePortfolioExample (main idle)
open NativePolicyExample (opening)
open NativeFunding (payer)
open SignedFunding (start)
open SignedExample (pk)
open StatementAuthorityExamples (word)
open StatementAuthority (Attempt)
open StatementPermit (run)
open StateRoot (Word)
open AssetAccess (Entry)
open AssetPath (Rule)
open ImageImports (Port)
open ComparedImages (Image Report)
open PermitFunding (people)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

def review (c : ImageData.Capture) (v : AssetIntent.Ticket → SwapIntent.Venue 2)
    (h : AssetIntent.Ticket → N3xIntent.Snapshot 2) (pad : NativeFinite.Defaults) : Review people 2 where
  audience := word 2
  snapshot := word 5
  capture := c
  store := ⟨"synthetic",[],[],fun _ => none⟩
  settings := settings v h pad
  plans := [main,idle]
  initial := start
  opening := opening
  inputs := []
  observations := []
  inspection := NativePrivateExample.inspection false
  profile := ⟨fun _ => false,fun _ => false⟩
  anchor := ⟨StatePoint.commitment none,[]⟩
  proofs := []

def ticket : Ticket := ⟨⟨payer,pk⟩,word 3,word 4,100,200⟩

variable {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {c : ImageData.Capture} {v : AssetIntent.Ticket → SwapIntent.Venue 2}
  {h : AssetIntent.Ticket → N3xIntent.Snapshot 2} {pad : NativeFinite.Defaults}

theorem ready (c v h pad) : Ready (review c v h pad) opening none := by
  refine ⟨⟨fun _ mem => by contradiction,rfl⟩,fun _ mem => by contradiction,fun _ => rfl,
    NativeFunding.matches_initial,NativeFunding.safe,.nil _ _,rfl,by decide +kernel,?_⟩
  rintro ⟨_,mem,_⟩
  contradiction

theorem empty (accepted : ImageData.verify plan files c = true) :
    read plan files entries table fs (review c v h pad) ticket = some [] := by
  unfold NativeStatementReader.read NativeControlAudit.wallet NativeControlAudit.audit
  simp only [review,NativeControl.prepare,NativeImageState.blocks,NativeImageState.intervals,
    NativeStateCatalog.prepare,List.map_nil,NativeControl.check,ite_true,
    NativeImageState.audit,accepted]
  rfl

def sample := {StatementAuthorityExamples.claim with
  network := List.replicate 32 171, opening := StatePoint.commitment none}

def attempt : Attempt := ⟨⟨word 2,word 3,150⟩,⟨word 4,
  "ijk0pgDHVuy52TIckl9tO4/kAINxcsut3JVBhyH6olpyhstyr28EyXpYYN4LZNk9X88Dc1XoFPJW3NOxG0zoBg=="⟩⟩

/-- Signature over the synthetic network, the actual empty tree
    commitment and the selected payer, using the published test key. -/
theorem signed : StatementAuthority.Authorized sample attempt := by
  refine ⟨rfl,rfl,rfl,by decide,by decide,StatementAuthority.key_iff.mp
    (StatementAuthority.derived EdVectors.conforms.1),EdDelivery.verify_iff.mp ?_⟩
  decide +kernel

theorem sequence (network : c.network = List.replicate 32 171) :
    run (describe (review c v h pad).base) [ticket] [] [attempt,attempt] =
      ⟨[word 4],[some ticket,none]⟩ := by
  have same : describe (review c v h pad).base ticket = sample := by
    unfold describe Review.base
    simp only [review,network]
    rfl
  have accepted : StatementPermit.authorize (describe (review c v h pad).base)
      [ticket] [] attempt = some ticket :=
    StatementPermit.authorize_iff.mpr ⟨by simp,rfl,by rw [same]; exact signed⟩
  have denied : StatementPermit.authorize (describe (review c v h pad).base)
      [ticket] [attempt.request.nonce] attempt = none :=
    StatementPermit.blocked List.mem_cons_self
  simp only [run,accepted,StatementPermit.advance,Option.isSome_some,ite_true,denied]
  rfl

theorem projection (network : c.network = List.replicate 32 171) :
    replies plan files entries table fs (review c v h pad) [ticket] [] [attempt,attempt] =
      [read plan files entries table fs (review c v h pad) ticket,none] := by
  rw [replies,StatementOutput.output,sequence network]; rfl

theorem failure (network : c.network = List.replicate 32 171)
    (bad : ImageData.verify plan files c = false) :
    replies plan files entries table fs (review c v h pad) [ticket] [] [attempt,attempt] =
      [none,none] ∧ spent (review c v h pad).base [ticket] [] [attempt,attempt] = [word 4] := by
  rw [projection network,spent,sequence network]
  refine ⟨?_,rfl⟩
  unfold NativeStatementReader.read NativeControlAudit.wallet NativeControlAudit.audit
  simp only [review,NativeControl.prepare,NativeImageState.blocks,NativeImageState.intervals,
    NativeStateCatalog.prepare,List.map_nil,NativeControl.check,ite_true,
    NativeImageState.audit,bad,Bool.false_eq_true,ite_false]
  rfl

def venue (_ : AssetIntent.Ticket) : SwapIntent.Venue 2 :=
  ⟨AssetPermitQuotes.pool 0,fun base => if base then 7 else 8,by decide,1,0⟩

def hub (_ : AssetIntent.Ticket) : N3xIntent.Snapshot 2 :=
  ⟨⟨⟨⟨1,1,1,1,by decide⟩,10,11,12,13,1,fun _ => 0⟩,
     0,⟨2500,2500,5000,by decide⟩,0,0,by decide,by decide⟩,
    ⟨0,false,false,fun _ => false,fun _ _ => false⟩,N3xExecution.Projection.emptyBook⟩

def defaults : NativeFinite.Defaults := ⟨"synthetic",[],none,pk⟩

def Accepted (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (c : ImageData.Capture) :=
    let audit := review c venue hub defaults
    Ready audit opening none ∧
    replies plan files entries table fs audit [ticket] [] [attempt,attempt] = [some [],none] ∧
    spent audit.base [ticket] [] [attempt,attempt] = [word 4] ∧
    NativeStatementReader.Result plan files reports ports entries table fs audit
      opening none [ticket] [] [] attempt [attempt] ticket [] main []

def Example (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ c : ImageData.Capture, ImageData.verify plan files c = true →
    c.network = List.replicate 32 171 → Accepted plan files reports ports entries table fs c

theorem verified (prior : NativeStatementReader.Checked plan files reports ports entries table fs) :
    Example plan files reports ports entries table fs := by
  intro c accepted network
  let readyNow := ready c venue hub defaults
  have eq : replies plan files entries table fs (review c venue hub defaults) [ticket] [] [attempt,attempt] =
      [some [],none] := by rw [projection network,empty accepted]
  refine ⟨ready _ _ _ _,eq,?_,?_⟩
  · rw [spent,sequence network]
  obtain ⟨t,os,b,shown⟩ := (prior _ opening none readyNow [ticket] [] [] attempt [attempt] []).mp (by
    rw [List.nil_append,eq]
    rfl)
  obtain rfl := List.mem_singleton.mp shown.authorization.member
  have selected := shown.paid.original.statement.selected
  have fixed : NativeWalletSelection.select (settings venue hub defaults)
      [main,idle] ticket.target = some main := by rfl
  have choice : b = main := Option.some.inj (selected.symm.trans fixed)
  subst b
  have result := (NativeControlAudit.recovered readyNow.linked readyNow.codec shown.paid.accepted).2
  change [] = os at result
  subst os
  exact shown

end SoraSwap.NativeStatementIdle

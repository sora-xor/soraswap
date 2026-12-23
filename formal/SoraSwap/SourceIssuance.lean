/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceBudget
import SoraSwap.WriterExample
import SoraSwap.AssetAlignmentExamples
import SoraSwap.SaleIssuance

/-!
One create_token_sale request with a positive treasury remainder.
The synthetic HTTP body is decoded against the real signature and
the three sites in the generated writer inventory. The approval is
used to establish ticket validity. Prediction receives no approval,
instruction list or treasury quote. Browser delivery, host grants and
branch feasibility outside the sale projection remain separate.
-/
namespace SoraSwap.SourceIssuance

open AssetPermitExamples (sale users network resolve)
open AssetAlignmentExamples (factory issue)
open AssetBindings (all)
open AssetAccess (Entry)
open AssetPath (Rule)
open SourceBatch (Inputs predict)
open SourceReplay (replay)
open SourceBudget (amount)
open SaleIssuance.Projection (unit create)
open Ledger (Backed)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option maxHeartbeats 500000

def ticket := sale.ticket
def key : RequestBook.Ticket := (0,ticket.request)
def ops : List (Ledger.Op 3) :=
  [⟨20,.registerOnce⟩,⟨20,.mint 1 (10 * unit)⟩,⟨20,.transfer 1 2 unit⟩]

def env (entries : List Entry) (table : List Rule) : Inputs 3 :=
  ⟨network,users,resolve,{WriterExample.model entries table with word := fun _ => issue},
    fun _ => none⟩

def authorized (e : Entry) :=
  decide (e.name = factory) && AssetAccess.admit e .register && AssetAccess.admit e .mint &&
    AssetAccess.admit e .transfer && AssetPath.reached e.plan .register &&
    AssetPath.reached e.plan .mint && AssetPath.reached e.plan .transfer

def present (entries : List Entry) (table : List Rule) :=
  entries.any authorized && SourceBatch.path (env entries table).model ticket

variable {entries : List Entry} {table : List Rule}

theorem valid : AssetIntent.Valid network users AssetSignatures.all ticket := by
  have approved := AssetPermitExamples.issuance
  rw [AssetPermitExamples.singleton] at approved
  exact (AssetPermit.compile_iff.mp approved).1

private theorem restore {t : AssetIntent.Ticket}
    (ok : AssetIntent.Valid network users AssetSignatures.all t) :
    WriterBody.restore users t.key t.request = some t := by
  have fields : WriterBody.decode users t.key t.request.body = some (WriterBody.input t) := by
    change WriterBody.parse users t.key (t.fields _) (t.fields _) (t.fields _) (t.fields _) = _
    have name := ok.name
    unfold AssetIntent.Ticket.root at name
    simp only [WriterBody.parse,ok.authority,ne_eq,not_true_eq_false,ite_false,ok.address,ok.entry,
      Option.bind_eq_bind,Option.bind_some,ok.resolver,← name,WriterBody.declared _ ok.declared,ok.read]
    rfl
  have entry : BodyCodec.decode t.request.body "entrypoint" = some t.method := ok.entry
  simp only [WriterBody.restore,fields,WriterBody.input,ok.resolver,entry,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem restored : WriterBody.restore users 0 ticket.request = some ticket :=
  restore valid

/-- Check the source registration arguments as well. The principal
    ledger alone does not represent the domain or decimal precision. -/
theorem binding :
    (AssetBinding.bind all ⟨[factory],0,.register⟩).map AssetBinding.Binding.write =
      some ⟨.register,[("asset_definition","sale_asset"),("name","\"SALE\""),
        ("spec","NumericSpec::fractional(28)"),("mintable","Mintable::Once"),
        ("owning_domain","owning_domain")]⟩ ∧
    (AssetBinding.bind all ⟨[factory],1,.mint⟩).map AssetBinding.Binding.write =
      some ⟨.mint,[("account","FactoryAccount"),("asset_definition","sale_asset"),
        ("amount","initial_supply")]⟩ := by
  decide +kernel

def missing : AssetInstruction.Resolution 3 :=
  {resolve with storage := {resolve.storage with accountAt := fun _ _ => none}}

theorem generated (entries : List Entry) (table : List Rule) :
    SourceBatch.quote (env entries table).model users resolve (fun _ => none) ticket = some ops ∧
    SourceBatch.quote (env entries table).model users missing (fun _ => none) ticket = none := by
  change SourceBatch.quote (env [] []).model users resolve (fun _ => none) ticket = some ops ∧
    SourceBatch.quote (env [] []).model users missing (fun _ => none) ticket = none
  decide +kernel

private theorem evaluate {t : AssetIntent.Ticket} {e : Inputs 3}
    (recover : WriterBody.restore users 0 t.request = some t)
    (v : AssetIntent.Valid network users AssetSignatures.all t) (h : e.network = network) (u : e.users = users)
    (path : SourceBatch.path e.model t = true) :
    predict e 0 t.request =
      (SourceBatch.quote e.model users e.resolve e.tick t).bind (fun xs =>
        if AssetAlignment.align e.model.functions e.resolve t (e.model.word t) xs
          then some xs else none) := by
  have good : t.check network users AssetSignatures.all = true := AssetIntent.check_iff.mpr v
  simp only [predict,h,u,recover,good,path,Bool.true_and,ite_true,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem predicted (hit : present entries table = true) :
    predict (env entries table) 0 ticket.request = some ops ∧
    predict {env entries table with resolve := missing} 0 ticket.request = none := by
  have path := (Bool.and_eq_true_iff.mp hit).2
  have align : AssetAlignment.align all resolve ticket issue ops = true :=
    AssetAlignmentExamples.issue_order.2.2.1
  constructor
  · rw [evaluate restored valid rfl rfl path]
    change (SourceBatch.quote (env entries table).model users resolve (fun _ => none) ticket).bind
      (fun xs => if AssetAlignment.align all resolve ticket issue xs then some xs else none) = _
    rw [(generated entries table).1,Option.bind_some,align]
    rfl
  · rw [evaluate (e := {env entries table with resolve := missing}) restored valid rfl rfl path]
    change (SourceBatch.quote (env entries table).model users missing (fun _ => none) ticket).bind _
      = none
    rw [(generated entries table).2,Option.bind_none]

/-- Owner, height and factory settings come from the example context.
    Resolve the economic parameters of this positive-price request with
    the same decimal and identifier readers as the instruction model. -/
def termsFrom (owner : Fin 3) (t : AssetIntent.Ticket) : Option (SaleIssuance.Terms 3) := do
  let read := fun name => (t.args.lookup name).bind AssetNumber.quantity
  let slot := fun name => do
    let z ← (t.args.lookup name).bind AssetNumber.integer
    if z < 0 then none else some z.toNat
  return ⟨owner,← resolve.storage.accountAt t.address "FactoryAccount",
    ← (t.args.lookup "treasury").bind resolve.account,
    ← (t.args.lookup "sale_asset").bind resolve.asset,
    ← (t.args.lookup "payment_asset").bind resolve.asset,
    ← read "initial_supply",← read "claim_inventory",← read "seed_inventory",
    ← read "unit_price",← read "soft_cap",← read "hard_cap",
    ← slot "claim_start_slot",← slot "claim_end_slot"⟩

def terms : SaleIssuance.Terms 3 :=
  ⟨0,1,2,20,10,10 * unit,6 * unit,3 * unit,125 * 10^26,unit,5 * unit,10,20⟩

def status : SaleIssuance.Status 3 := ⟨0,true,true,1,10,1⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 5 * unit else 0,
   fun a i => if a = 10 ∧ i = 0 then 5 * unit else 0⟩
def created : SaleIssuance.State 3 :=
  ⟨Ledger.commit allow opening ops,Launchpad.initial terms.claims terms.seed,terms.supply⟩

theorem configured :
    (WriterBody.restore users 0 ticket.request).bind (termsFrom 0) = some terms ∧
    (ticket.fields "authority").bind resolve.account = some status.caller ∧
    SaleIssuance.Projection.issue terms = ops ∧
    create terms status allow opening = some created := by
  rw [restored,valid.authority]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem conserved :
    Backed created.ledger ∧
    created.ledger.supply 20 = 10 * unit ∧ created.ledger.balance 20 1 = 9 * unit ∧
    created.ledger.balance 20 2 = unit ∧ created.ledger.policy 20 = .closed ∧
    ∀ host more, (Ledger.commit host created.ledger more).policy 20 = .closed ∧
      (Ledger.commit host created.ledger more).supply 20 ≤ 10 * unit := by
  have start : Backed opening := by
    intro a
    by_cases pay : a = 10
    · subst a; rfl
    simp [opening,pay]; rfl
  obtain ⟨_,_,_,total,held,sent,closed⟩ := SaleIssuance.issuance configured.2.2.2 start
  exact ⟨Ledger.batch_preserves allow ops start,total,held,sent,closed,
    SaleIssuance.no_reissuance configured.2.2.2 start⟩

theorem otherAssets (a : Ledger.Asset) (other : a ≠ 20) :
    created.ledger.policy a = opening.policy a ∧
    created.ledger.supply a = opening.supply a ∧
    created.ledger.balance a = opening.balance a := by
  have ran := (SaleIssuance.accepted configured.2.2.2).2.1
  rw [configured.2.2.1] at ran
  simp only [ops,Ledger.run] at ran
  obtain ⟨u,register,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨v,mint,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨w,send,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨p,s,b⟩ := Ledger.frame send a other
  obtain ⟨p',s',b'⟩ := Ledger.frame mint a other
  obtain ⟨p'',s'',b''⟩ := Ledger.frame register a other
  exact ⟨p.trans (p'.trans p''),s.trans (s'.trans s''),b.trans (b'.trans b'')⟩

def denyTransfer : Ledger.Admit 3 := fun _ op => match op.action with
  | .transfer .. => false
  | _ => true

theorem rollback :
    (Ledger.run denyTransfer opening (ops.take 2)).isSome = true ∧
    create terms status denyTransfer opening = none ∧
    Ledger.commit denyTransfer opening ops = opening := by
  exact ⟨rfl,rfl,rfl⟩

def batch : PostedHistory.Batch 3 := ⟨factory,some key,ops⟩

theorem calculated (hit : present entries table = true) :
    SourceAudit.calculate (env entries table) key = some batch := by
  have read : WriterBody.restore (env entries table).users key.1 key.2 = some ticket := restored
  have price : predict (env entries table) key.1 key.2 = some ops := (predicted hit).1
  simp only [SourceAudit.calculate,read,price,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem replayed (hit : present entries table = true) :
    replay (env entries table) opening [key] = some created.ledger ∧
    replay (env entries table) created.ledger [key] = none ∧
    replay (env entries table) opening [key,key] = none := by
  simp only [replay,SourceAudit.reconstruct,List.mapM_cons,List.mapM_nil,calculated hit,
    Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem counted (hit : present entries table = true) :
    amount (env entries table) 20 AssetHistory.registrations [key] = 1 ∧
    amount (env entries table) 20 AssetHistory.mints [key] = 1 ∧
    amount (env entries table) 20 Ledger.issued [key] = 10 * unit ∧
    amount (env entries table) 20 Ledger.destroyed [key] = 0 := by
  have ok : SourceAudit.reconstruct (env entries table) [key] = some [batch] := by
    rw [SourceAudit.reconstruct,List.mapM_cons,calculated hit]
    rfl
  simp only [SourceBudget.computed ok]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Closed mint policy also persists after burns. A subsequent
    registration or mint fails for every destination, amount and grant. -/
theorem sealed (host : Ledger.Admit 3) (more : List (Ledger.Op 3)) (again : Ledger.Admit 3)
    (toWallet : Fin 3) (q : Nat) :
    let s := Ledger.commit host created.ledger more
    Ledger.step again s ⟨20,.registerOnce⟩ = none ∧
    Ledger.step again s ⟨20,.mint toWallet q⟩ = none := by
  have closed := (conserved.2.2.2.2.2 host more).1
  simp [Ledger.step,Ledger.allowed,closed]

structure Result (entries : List Entry) (table : List Rule) : Prop where
  authority : ∃ e ∈ entries, authorized e = true
  request : WriterBody.restore users 0 ticket.request = some ticket
  source : predict (env entries table) 0 ticket.request = some ops
  incomplete : predict {env entries table with resolve := missing} 0 ticket.request = none
  saleTerms : (WriterBody.restore users 0 ticket.request).bind (termsFrom 0) = some terms
  issued : create terms status allow opening = some created
  state : replay (env entries table) opening [key] = some created.ledger
  duplicate : replay (env entries table) opening [key,key] = none
  registered : amount (env entries table) 20 AssetHistory.registrations [key] = 1
  minted : amount (env entries table) 20 AssetHistory.mints [key] = 1
  supply : amount (env entries table) 20 Ledger.issued [key] = created.ledger.supply 20
  backed : Backed created.ledger
  split : created.ledger.supply 20 = 10 * unit ∧ created.ledger.balance 20 1 = 9 * unit ∧
    created.ledger.balance 20 2 = unit
  frame : ∀ a, a ≠ 20 → created.ledger.balance a = opening.balance a ∧
    created.ledger.supply a = opening.supply a
  final : ∀ host more, (Ledger.commit host created.ledger more).policy 20 = .closed ∧
    (Ledger.commit host created.ledger more).supply 20 ≤ 10 * unit

theorem checked (hit : present entries table = true) : Result entries table := by
  obtain ⟨price,missingState⟩ := predicted hit
  obtain ⟨run,_,duplicate⟩ := replayed hit
  obtain ⟨registered,minted,supply,_⟩ := counted hit
  obtain ⟨backed,total,held,sent,_,final⟩ := conserved
  exact ⟨List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).1,restored,price,missingState,
    configured.1,configured.2.2.2,run,duplicate,registered,minted,supply.trans total.symm,backed,
    ⟨total,held,sent⟩,fun a h => And.symm (otherAssets a h).2,final⟩

def entry : Entry :=
  ⟨factory,true,.assetOps,.both (.write .register) (.both (.write .mint) (.write .transfer))⟩

theorem concrete :
    Result [entry] [⟨entry,AssetRoutes.«launchpad.sale_factory.create_token_sale»⟩] :=
  checked (by decide +kernel)

end SoraSwap.SourceIssuance

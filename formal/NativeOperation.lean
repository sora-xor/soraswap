/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadReceipt
import NativeOperationPaths
import SoraSwap.PostedLeg
import SoraSwap.RetainedEvent

/-!
Each retained event has a specific instruction in a specific invocation.
Tie it to the ABI decoding and source path of that exact approval, the
earliest browser source, and the state changes at the same journal row.
All witnesses live in Prop. The output remains the original record list.
-/
namespace SoraSwap.NativeOperation
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open SignerTimeline (Population)
open MultiSigner (Step)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

open NativePrivateRelease (Inspection)
open InlineEnrollment (Provided)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : Inspection}

open MultiSigner (ledger)
open NativeSeriesProof (approvals)
open NativeOperationPaths (Aligned)
open AssetSignatures (all)
open PostedLeg (Frames log)

variable {i : Nat} {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

/-- Native principal keys at the corresponding Kotodama account slots.
    The account paying a charge need not be the actor of its handler. -/
def slotKey : LedgerEvent → String → Option Iroha.AssetKey
  | .move src _ _, "source" => some src
  | .move _ dst _, "destination" => some dst
  | .mint dst _, "account" => some dst
  | .burn src _, "account" => some src
  | _, _ => none

theorem slotKey_event {slot : String} {index : Fin n} (m : NativeScale.Layout n)
    (present : (slot,.account index) ∈ AssetOperands.fields op) :
    slotKey (m.event op) slot = some (m.key op.asset index) := by
  cases op with
  | mk asset action =>
    cases action <;> simp [AssetOperands.fields] at present
    all_goals
      first
      | rcases present with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
      | obtain ⟨rfl,rfl⟩ := present; rfl

def RootAccounts (m : NativeScale.Layout n) (ρ : AssetInstruction.Resolution n)
    (account : String) (b : AssetBinding.Binding) (op : Ledger.Op n) (e : LedgerEvent) :=
  ∀ slot, (slot,.account) ∈ AssetOperands.slots b.write.kind →
    AssetOperands.FromAuthority b slot →
    ∃ index, ρ.account account = some index ∧
      (slot,.account index) ∈ AssetOperands.fields op ∧
      slotKey e slot = some (m.key op.asset index)

theorem rootAccounts {ρ : AssetInstruction.Resolution n} {account : String}
    {t : AssetIntent.Ticket} {b : AssetBinding.Binding}
    (m : NativeScale.Layout n) (selected : t.fields "authority" = some account)
    (matched : AssetOperands.Matched ρ t b op) (posted : m.event op = e) :
    RootAccounts m ρ account b op e := by
  intro slot decl path
  obtain ⟨index,mem,hit⟩ := matched.slot selected decl path
  exact ⟨index,hit,mem,by rw [← posted]; exact slotKey_event m mem⟩

/-- The physical definition and each account key have an independently
    resolved source at this exact ordinal of the signed request. -/
def eventAsset : LedgerEvent → Option Iroha.AssetDefId
  | .define a _ => some a
  | .move key _ _ | .mint key _ | .burn key _ => some key.definition
  | _ => none

theorem eventAsset_event (m : NativeScale.Layout n) (o : Ledger.Op n) :
    eventAsset (m.event o) = some (m.id o.asset) := by
  cases o with
  | mk a action => cases action <;> simp [NativeScale.Layout.event,eventAsset,m.definition]

def PrincipalKeys (m : NativeScale.Layout n) (ρ : AssetInstruction.Resolution n)
    (t : AssetIntent.Ticket) (i : Nat) (b : AssetBinding.Binding) (o : Ledger.Op n)
    (e : LedgerEvent) : Prop :=
  (∃ src, AssetPrincipal.select t.signature b "asset_definition" = some src ∧
    src.kind = .asset ∧ AssetPrincipal.read ρ t i src = some (.asset o.asset) ∧
    eventAsset e = some (m.id o.asset)) ∧
  ∀ slot, (slot,.account) ∈ AssetOperands.slots b.write.kind →
    ∃ src index key, AssetPrincipal.select t.signature b slot = some src ∧
      src.kind = .account ∧ AssetPrincipal.read ρ t i src = some (.account index) ∧
      slotKey e slot = some key ∧ key = m.key o.asset index ∧ key.definition = m.id o.asset

theorem principalKeys {ρ : AssetInstruction.Resolution n} {t : AssetIntent.Ticket}
    {b : AssetBinding.Binding} (m : NativeScale.Layout n)
    (matched : AssetOperands.Matched ρ t b op) (bound : AssetPrincipal.Bound ρ t b i op)
    (posted : m.event op = e) : PrincipalKeys m ρ t i b op e := by
  rw [← posted]
  obtain ⟨src,chosen,kind,hit⟩ := bound.asset
  refine ⟨⟨src,chosen,kind,hit,eventAsset_event m op⟩,?_⟩
  intro slot decl
  rw [matched.kind] at decl
  obtain ⟨source,index,sel,ty,read,present⟩ := bound.account decl
  exact ⟨source,index,_,sel,ty,read,slotKey_event m present,rfl,m.definition _ _⟩

def Signed (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p))
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) : Prop :=
  ∃ l x r first last t k req j delivery sig prior b later approval vs line site binding,
    bs = prior ++ b :: later ∧
    (∃ head tail, pre = NativeSeriesProof.physical prior ++ head ∧
      post = tail ++ NativeSeriesProof.physical later ∧
      NativeEffects.trace (NativeDirect.segments b.rows) = head ++ e :: tail) ∧
    steps bs = l ++ .invoke x :: r ∧ x.inv.entry = root ∧
    x.inv.ops = first ++ op :: last ∧
    (log s l).length + first.length = (pre.filter relevant).length ∧
    OperationDelta.At x.inv.auth (ledger s l) first op last t u v ∧
    x.tag = some (k,req) ∧ SharedSafety.Earliest l k req j delivery ∧
    approval ∈ b.scope.approvals ∧
    ApprovalSites.Checked table fs b.scope.word b.scope.network b.scope.users all
      b.scope.resolve (approvals (ledger s (steps prior)) b) k req.val approval vs x.inv.ops ∧
    ApprovalSites.Line fs b.scope.word b.scope.resolve (b.scope.users k).account
      approval vs first.length line site binding op ∧
    approval.ticket.signature.root = root.name ∧ approval.ticket.request = delivery.sent.req ∧
    BrowserSubmission.Bound delivery sig ∧ NativePermits.WireEvidence delivery ∧
    approval.ticket.address = delivery.prep.stable.target.address ∧
    approval.ticket.method = delivery.prep.stable.target.entrypoint ∧
    (b.scope.users k).account = delivery.prep.raw.scope.account ∧
    AssetPayload.encode approval.ticket.args = delivery.prep.payload ∧
    p.verification k = derive (p.secret j) ∧
    p.fields j req.val.body "authority" =
      some (Authority.Projection.authority d.chain (derive (p.secret j))) ∧
    NativeRequest.Read d plans s bs xs pre e l r k req j delivery ∧
    ArgumentOperands.Bound delivery b.scope.resolve approval.ticket vs binding op ∧
    RecordBinding.Certified delivery approval.ticket vs ∧
    MixedBinding.Certified d.chain delivery approval.ticket vs ∧
    CallBinding.Certified d.chain delivery approval.ticket vs ∧
    PayloadBinding.Certificate d.chain delivery approval.ticket vs sig ∧
    ArgumentVerifier.compare (DetachedSigning.Projection.digest p.blake)
      delivery.prep (ArgumentVerifier.observed delivery) = true ∧
    RequestDigests.Verified delivery.sent sig ∧
    RootAccounts d.layout b.scope.resolve
      (Authority.Projection.authority d.chain (derive (p.secret j))) binding op e ∧
    PrincipalKeys d.layout b.scope.resolve approval.ticket first.length binding op e ∧
    ∀ key, 0 < NativeWallet.paid key e → d.protect key.account = true →
      key.account = NativeOwnerRules.owner d.encoding (derive (p.secret j))

structure Receipt (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p)) (os : List Record)
    (i : Nat) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) : Prop where
  event : RetainedEvent.At relevant (events os) i pre e post
  native : d.layout.event op = e
  frames : Frames s (steps bs) i root op u v
  signed : Signed table fs d plans s bs xs pre e post root op u v

theorem Receipt.unique {other : Entry} {q : Ledger.Op n} {l r : List LedgerEvent}
    {f : LedgerEvent} {y z : Ledger.State n}
    (one : Receipt table fs d plans s bs xs os i pre e post root op u v)
    (two : Receipt table fs d plans s bs xs os i l f r other q y z) :
    pre = l ∧ e = f ∧ post = r ∧ root = other ∧ op = q ∧ u = y ∧ v = z := by
  obtain ⟨a,b,c⟩ := one.event.unique two.event
  exact ⟨a,b,c,one.frames.unique two.frames⟩

theorem receipt (abi : AssetABI.Complete entries all) (cert : AssetBinding.Complete table all fs)
    (reviewed : Aligned table fs s bs)
    (position : RetainedEvent.At relevant (events os) i pre e post)
    (proof : NativeCredentials.Authorized derive d s bs pre e post
      (NativeRequest.Read d plans s bs xs pre e)) :
    ∃ root op u v, Receipt table fs d plans s bs xs os i pre e post root op u v := by
  obtain ⟨l,x,r,first,o,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,name,bound,wire,
    address,method,account,payload,confirm,pk,header,via,owner⟩ := proof
  have approved := ArgumentDelivery.Approved.ticket abi issued.valid payload via.2.1
  obtain ⟨args,checked⟩ := ApprovalSites.checked abi cert (reviewed _ _ _ blocks) issued
  obtain ⟨line,site,binding,meaning⟩ := checked.sites first o last leg
  have body := issued.record.2.2.trans early.1.2.2.1
  have rank : (log s l).length + first.length = (pre.filter relevant).length := by
    simp [before,NativeScale.events,log]
  obtain ⟨left,right,delta⟩ := OperationDelta.run_iff.mp (leg ▸ ran)
  refine ⟨x.inv.entry,o,left,right,position,atEvent,
    PostedLeg.frames loc leg ran (rank.trans position.rank) delta,?_⟩
  have arguments := ArgumentOperands.establish abi issued.valid approved body meaning.source
  have mixed := MixedBinding.establish d.chain issued.valid.declared arguments
  have call := CallBinding.establish issued.valid approved mixed address method
  have certified := PayloadBinding.establish call bound (via.2.2 sig bound)
    (by rw [← early.1.2.2.1]; exact header)
    (ObjectSize.admitted abi issued.valid arguments.typed)
  have selected := issued.valid.authority
  rw [issued.record.2.1,account] at selected
  have verified := bound.authority
  rw [← early.1.2.2.1] at verified
  have signer := selected.trans (verified.symm.trans header)
  exact ⟨l,x,r,first,last,t,k,req,j,delivery,sig,prior,b,later,a,args,line,site,binding,
    blocks,interval,loc,rfl,leg,rank,delta,tag,early,listed,checked,meaning,name,body,bound,wire,
    address,method,account,payload,pk,header,via,
    arguments,RecordBinding.establish issued.valid.declared arguments,
    mixed,call,certified,
    ArgumentVerifier.replay approved,via.2.2 sig bound,
    rootAccounts d.layout signer meaning.source.matched atEvent,
    principalKeys d.layout meaning.source.matched meaning.principals atEvent,owner⟩

end SoraSwap.NativeOperation

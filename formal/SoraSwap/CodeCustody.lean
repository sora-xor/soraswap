/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeJournalExamples
import SoraSwap.CustodyExamples

/-!
One receipt for the charged credential, earliest browser delivery,
signing files and compiled source site. The candidate image must have
a checked origin. This does not certify a live instruction trace.
-/
namespace SoraSwap.CodeCustody
open AssetBindings (all)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open MultiSigner (events journal Step Row)
open SignerTimeline (Population)
open SourceAudit (fromModel Reviewed)
open SourceBatch (Tick)
open CodePolicy (Loaded)
open CodeTargets (Hash Directory)
open WriterAmounts (Model Explained)
open WriterCustody (Sessions Audited)
open PostedHistory (Policy batch posted)

variable {n : Nat} {p : Population} {d : Policy n} {m : Model n} {s : Ledger.State n}
  {ticks : Ticket → Option (Tick n)} {xs : List (Step p n)} {logs : Sessions p}
  {before after : List (Row n)} {row : Row n} {files : List Loaded} {hash : Hash} {dir : Directory}

def Evidence (files : List Loaded) (logs : Sessions p) (d : Policy n) (m : Model n)
    (ticks : Ticket → Option (Tick n)) (s : Ledger.State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n)) : Prop :=
  ∃ l x r left right u v t a req vs line site b j delivery pre post image card,
    WriterReceipt.Receipt d s xs before row after l x r left right u v t a req ∧
    ApprovalSites.Line m.functions m.word d.resolve (d.users a.ticket.key).account a vs
      left.length line site b row.op ∧
    Explained d m a req b x.inv.ops left.length row.op ∧
    SharedSafety.Secure xs l r t a.ticket.key req ∧
    SharedSafety.Earliest l a.ticket.key req j delivery ∧
    WriterDisclosure.Fields p a.ticket j delivery ∧
    events l = pre ++ .send j (.browser delivery) :: post ∧
    KeyCustody.Evidence p a.ticket.key req j delivery (logs pre j delivery) ∧
    image ∈ files ∧
    CodeJournal.Witness (fromModel d m ticks) a.ticket left.length image card site b row.op ∧
    (∀ other candidate, CodeApproval.Selected other candidate a.ticket site b d.resolve left.length row.op →
      candidate = card) ∧
    ∀ (f : SourceScope.Defaults n) slot value, (slot,value) ∈ AssetOperands.fields row.op →
      CodeJournal.read (CodeScoped.isolate (fromModel d m ticks) a.ticket f)
        a.ticket left.length b slot = some value

theorem locate (code : CodeOrigins.Result files m.entries hash dir)
    (functions : m.functions = all) (ok : Reviewed d m ticks s xs)
    (linked : WriterCustody.Evidence logs d m s xs before row after) :
    Evidence files logs d m ticks s xs before row after := by
  obtain ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,j,delivery,recpt,approved,source,_,amount,
    secure,early,_,exposed,pre,post,loc,custody⟩ := linked
  have binding := ok.source.bindings
  have aligned := ok.source.aligned
  rw [functions] at binding aligned
  obtain ⟨first,other,rest,target,cut,index,_,found,image,mem,card,selected⟩ :=
    CodeApproval.locate code binding aligned approved.issued recpt.inside
  have same : (m.word a.ticket)[left.length]? = some other := by
    rw [cut,← index,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  cases Option.some.inj (source.position.symm.trans same)
  have identified := source.binding
  rw [functions] at identified
  cases Option.some.inj (identified.symm.trans found)
  have active : x.inv.ops ≠ [] := by simp [recpt.inside]
  have position := PostedHistory.occurrence recpt.history recpt.completed active
  have seen : batch x ∈ posted s xs := by rw [position]; simp
  obtain ⟨k,q,tag,price,_⟩ := SourceAudit.occurrence ok seen
  simp only [batch,recpt.tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
  obtain ⟨rfl,rfl⟩ := tag
  change SourceBatch.predict _ _ _ = some x.inv.ops at price
  have w : CodeJournal.Witness (fromModel d m ticks) a.ticket left.length image card site b row.op := by
    refine ⟨selected,?_⟩
    simp [CodeJournal.predicted,recpt.request,price,recpt.inside]
  have live : left.length < (m.word a.ticket).length := by rw [cut]; simp; omega
  refine ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,j,delivery,pre,post,image,card,recpt,source,amount,
    secure,early,exposed,loc,custody,mem,w,fun _ _ alt => CodeApproval.unique alt selected,?_⟩
  intro f slot value hit
  rw [← CodeScoped.same f (env := fromModel d m ticks) live]
  exact CodeJournal.values w hit

def Checked (entries : List AssetAccess.Entry) (table : List Rule) :=
  ∀ {n : Nat} {p : Population} {files : List Loaded} {hash : Hash} {dir : Directory}
    (d : Policy n) (word : Ticket → List Site) (pool : Ticket → SwapIntent.Venue n)
    (hub : Ticket → N3xIntent.Snapshot n) (ticks : Ticket → Option (Tick n))
    (s : Ledger.State n) (xs : List (Step p n)) (logs : Sessions p),
    let m : Model n := ⟨entries,table,all,word,pool,hub⟩
    CodeOrigins.Result files entries hash dir →
    Reviewed d m ticks s xs → SharedSafety.Coherent (events xs) →
    SharedSafety.accept d.users s xs (WriterAudit.permits d) = true →
    Audited logs (events xs) → ∀ before row after, journal s xs = before ++ row :: after →
    Evidence files logs d m ticks s xs before row after

theorem verified {entries : List AssetAccess.Entry} {table : List Rule}
    (proof : WriterCustody.Checked entries table all) : Checked entries table := by
  intro n p files hash dir d word pool hub ticks s xs logs model code ok directory pass sessions before row after split
  exact locate code rfl ok (proof d word pool hub s xs logs sessions ok.source.aligned ok.source.swaps
    ok.source.hubs directory pass ok.codec before row after split)

open DlmmAuditExamples (policy history paidOnce)
open LiquidityPostedExamples (opening)
open WriterExample (model present alignment)

def Deposit (files : List Loaded) (entries : List AssetAccess.Entry) (table : List Rule) :=
  Evidence files CustodyExamples.logs policy (model entries table) (fun _ => none)
    opening history [] WriterExample.row []

theorem deposit {entries : List AssetAccess.Entry} {table : List Rule}
    (code : CodeOrigins.Result files entries hash dir) (proof : Checked entries table)
    (abi : AssetABI.Complete entries AssetSignatures.all)
    (bindings : AssetBinding.Complete table AssetSignatures.all all)
    (inventory : AmountBindingCoverage.Checked table AssetSignatures.all all)
    (hit : table.any present = true) : Deposit files entries table := by
  exact proof policy WriterExample.word (fun _ => SwapContinuityExamples.before) (fun _ => WriterExample.hub)
    (fun _ => none) opening history CustodyExamples.logs code
    ⟨⟨abi,bindings,inventory,alignment hit,rfl,rfl⟩,paidOnce,fun _ => rfl,rfl⟩
    DlmmKeyExamples.coherent DlmmKeyExamples.checked (fun _ _ d _ _ => CustodyExamples.observed d)
    [] WriterExample.row [] rfl

end SoraSwap.CodeCustody

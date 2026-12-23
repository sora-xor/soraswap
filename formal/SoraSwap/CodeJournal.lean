/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeApproval
import SoraSwap.SourceAudit

/-!
For each committed row of an audited journal, retain the signer receipt,
ledger equations and the physical site selected by that same approved
position. Read any missing price through the independent batch prediction.
This does not identify the instruction actually executed by a live VM.
-/
namespace SoraSwap.CodeJournal
open CodePolicy (Loaded)
open CodeCatalog (Card)
open CodeTargets (Hash Directory)
open SourceBatch (Inputs Tick predict)
open SourceAudit (Reviewed fromModel)
open PostedHistory (Policy batch posted)
open AssetBinding (Binding)
open AssetBindings (all)
open AssetIntent (Ticket)
open AssetPath (Site)
open AssetOperands (Operand fields)
open MultiSigner (Step Row journal)
open Ledger (State Op)
open WriterAmounts (Model)
open CodeDelivery (Preserves Opening Reads Sale observe)

variable {n i : Nat} {p : SignerTimeline.Population} {xs : List (Step p n)}
  {d : Policy n} {m : Model n} {ticks : Ticket → Option (Tick n)} {s : State n}
  {before after : List (Row n)} {row : Row n} {files : List Loaded}
  {hash : Hash} {dir : Directory}
  {α β : Type} {t : Ticket} {b : Binding} {site : Site} {x : Loaded}
  {c : Card} {o : Op n} {env : Inputs n}

def predicted (env : Inputs n) (t : Ticket) (i : Nat) : Option (Op n) := do
  let ops ← predict env t.key t.request
  ops[i]?

def read (env : Inputs n) (t : Ticket) (i : Nat) (b : Binding) (slot : String) := do
  let op ← predicted env t i
  if slot = "amount" then
    match SourceWrite.quantity env.resolve t i b op.asset with
    | some q => return Operand.quantity q
    | none =>
      guard ((AssetOperands.reference t.signature b "amount").isNone &&
        (AmountRead.select b).isNone && (AmountFormula.select b).isNone &&
        (AmountLocal.select b).isNone)
      guard (op.action matches .transfer .. | .mint .. | .burn ..)
      return Operand.quantity (LedgerScale.amount op.action)
  else SourceWrite.principal env.resolve t i b slot

structure Witness (env : Inputs n) (t : Ticket) (i : Nat) (x : Loaded) (c : Card)
    (site : Site) (b : Binding) (o : Op n) : Prop where
  selected : CodeApproval.Selected x c t site b env.resolve i o
  prediction : predicted env t i = some o

theorem predictedField {slot : String} {v : Operand n}
    (aligned : CodeReadback.Aligned env.resolve t b i o) (price : predicted env t i = some o)
    (mem : (slot,v) ∈ fields o) : read env t i b slot = some v := by
  simp only [read,price,Option.bind_eq_bind,Option.bind_some]
  rcases CodeReadback.field mem with ⟨rfl,rfl⟩ | ⟨other,kind⟩
  · have live : (o.action matches .transfer .. | .mint .. | .burn ..) = true := by
      rcases o with ⟨_,op⟩
      cases op <;> simp [fields] at mem ⊢
    simp only [↓reduceIte]
    rcases CodeReadback.measured aligned mem with got | miss
    · rw [got]; rfl
    · have none := CodeReadback.unresolved (ρ := env.resolve) (i := i) (o := o)
        (slot := "amount") ⟨rfl,miss⟩
      simp [CodeReadback.read] at none
      obtain ⟨a,r,f,l⟩ := miss
      simp [none,live,guard,a,r,f,l]
  · simpa [other] using SourceWrite.resolves aligned.principal mem kind

theorem values {slot : String} {v : Operand n} (w : Witness env t i x c site b o)
    (mem : (slot,v) ∈ fields o) : read env t i b slot = some v :=
  predictedField w.selected.matched w.prediction mem

def Interprets (env : Inputs n) (t : Ticket) (i : Nat) (b : Binding)
    (source : String → β) (decode : β → Option (Operand n)) :=
  ∀ pair ∈ b.write.args, ∀ v, read env t i b pair.1 = some v →
    decode (source pair.2) = some v

theorem delivered (w : Witness env t i x c site b o)
    {machine : CodeSelection.Algebra α} {host : CodePublish.Primitives α}
    {view : α → β} {source : String → β} {decode : β → Option (Operand n)}
    (reads : Reads x.file machine view source) (prior : Opening c machine view source)
    (sale : Sale c host view source) (keep : Preserves c machine host view)
    (meaning : Interprets env t i b source decode) :
    ∃ frame, observe x.file c machine host view = some frame ∧
      ∀ slot v, (slot,v) ∈ fields o →
        ∃ expr, (slot,expr) ∈ b.write.args ∧
          (slot,source expr) ∈ (AssetBinding.schema (AssetTrace.kind o.action)).zip frame ∧
          decode (source expr) = some v := by
  have ok := w.selected
  refine ⟨_,CodeDelivery.delivered ok.site.delivery reads prior sale keep,?_⟩
  intro slot v mem
  obtain ⟨expr,seen,passed⟩ := CodeApproval.argument ok mem (view machine.zero) source
  exact ⟨expr,seen,passed,meaning _ seen _ (values w mem)⟩

def Located (files : List Loaded) (d : Policy n) (m : Model n)
    (ticks : Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n)) :=
  ∃ l call r left right u v final a req,
    WriterReceipt.Receipt d s xs before row after l call r left right u v final a req ∧
    ∃ earlier site later b, m.word a.ticket = earlier ++ site :: later ∧
      earlier.length = left.length ∧ later.length = right.length ∧
      AssetBinding.bind all site = some b ∧
      ∃ x ∈ files, ∃ c, Witness (fromModel d m ticks) a.ticket left.length x c site b row.op

theorem locate (code : CodeOrigins.Result files m.entries hash dir)
    (functions : m.functions = all) (ok : Reviewed d m ticks s xs)
    (split : journal s xs = before ++ row :: after) : Located files d m ticks s xs before row after := by
  obtain ⟨l,call,r,left,right,u,v,final,a,req,receipt⟩ :=
    WriterReceipt.atRow ok.audit ok.codec split
  have active : call.inv.ops ≠ [] := by simp [receipt.inside]
  have postedCall := PostedHistory.occurrence receipt.history receipt.completed active
  have member : batch call ∈ posted s xs := by rw [postedCall]; simp
  obtain ⟨k,q,tag,price,_⟩ := SourceAudit.occurrence ok member
  obtain ⟨j,request,tag',_,issued⟩ := receipt.approved
  simp only [batch,receipt.tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag tag'
  obtain ⟨rfl,rfl⟩ := tag
  obtain ⟨rfl,rfl⟩ := tag'
  have binding := ok.source.bindings
  have aligned := ok.source.aligned
  rw [functions] at binding aligned
  obtain ⟨early,site,late,b,cut,index,tail,seen,x,loaded,c,selected⟩ :=
    CodeApproval.locate code binding aligned issued receipt.inside
  refine ⟨l,call,r,left,right,u,v,final,a,req,receipt,early,site,late,b,cut,index,tail,seen,
    x,loaded,c,selected,?_⟩
  change predict _ _ _ = some call.inv.ops at price
  simp [predicted,receipt.request,price,receipt.inside]

end SoraSwap.CodeJournal

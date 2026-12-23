/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Events
import SoraSwap.CodeScoped

/-!
For each committed row, locate the exact current instruction for the
approved writer and ordinal. Retain the signer, ledger equations, caller
paths and source prediction. Different instructions may use the same
host service, so an opcode alone cannot identify the approved write.
-/
namespace SoraSwap.CodeC10Receipt
open CodeC10Policy (Loaded)
open CodeC10Image (text)
open CodeC10Dispatch (Table)
open CodeC10Catalog (book)
open CodeJournal (predicted read)
open CodeCatalog (Card)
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
open CodeDelivery (expected)

variable {n i : Nat} {p : SignerTimeline.Population} {xs : List (Step p n)}
  {d : Policy n} {m : Model n} {ticks : Ticket → Option (Tick n)} {s : State n}
  {before after : List (Row n)} {row : Row n} {files : List Loaded}
  {table : Table}
  {α β : Type} {t : Ticket} {b : Binding} {site : Site} {x : Loaded}
  {c : Card} {o : Op n} {env : Inputs n}


structure Witness (env : Inputs n) (t : Ticket) (i : Nat) (c : Card)
    (site : Site) (b : Binding) (o : Op n) : Prop where
  matched : CodeReadback.Aligned env.resolve t b i o
  function : c.name = AssetOperands.writer t.signature.root b.calls
  ordinal : c.ordinal = site.ordinal
  write : c.write = b.write
  operation : c.op = site.kind
  ledger : c.op = AssetTrace.kind o.action
  prediction : predicted env t i = some o

theorem unique {a : Card} (left : c ∈ book) (right : a ∈ book)
    (l : Witness env t i c site b o) (r : Witness env t i a site b o) : c = a :=
  CodeC10Catalog.key left right (Prod.ext (l.function.trans r.function.symm)
    (l.ordinal.trans r.ordinal.symm))

def Located (files : List Loaded) (table : Table) (d : Policy n) (m : Model n)
    (ticks : Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n)) :=
  ∃ l call r left right u v final a req,
    WriterReceipt.Receipt d s xs before row after l call r left right u v final a req ∧
    ∃ earlier site later b, m.word a.ticket = earlier ++ site :: later ∧
      earlier.length = left.length ∧ later.length = right.length ∧
      AssetBinding.bind all site = some b ∧
      ∃ x ∈ files, ∃ c, c ∈ book ∧ c.owner = x.file.owner ∧
        CodeC10Coverage.Covered files table x c ∧
        (∀ root ∈ x.directory, CodeC10Steps.Visit (text x.file) (root.address / 4) c.pc ↔
          CodeLocal.Calls x.file.owner (CodeC10Entry.title x root) c.name) ∧
        Witness (fromModel d m ticks) a.ticket left.length c site b row.op

theorem locate (code : CodeC10Coverage.Verified files m.entries table)
    (functions : m.functions = all) (ok : Reviewed d m ticks s xs)
    (split : journal s xs = before ++ row :: after) : Located files table d m ticks s xs before row after := by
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
  obtain ⟨_,_,_,_,early,site,late,b,f,_,cut,index,tail,seen,mem,name,_,_,chain,matchOp,who,q⟩ :=
    AssetAlignment.locate binding aligned issued receipt.inside
  obtain ⟨g,inside,target,atIndex,kind,fit⟩ := CodeApproval.terminal chain mem
  rw [name] at target
  obtain ⟨c,card,writer,pos,document,x,loaded,selected,_,paths⟩ :=
    CodeC10Entry.write code.delivery.writers ⟨g,inside,target,atIndex⟩
  have owner := selected.owner.symm
  have declared : c.op = b.write.kind := congrArg AssetBinding.Write.kind document
  refine ⟨l,call,r,left,right,u,v,final,a,req,receipt,early,site,late,b,cut,index,tail,seen,
    x,loaded,c,card,owner,CodeC10Coverage.inputs code loaded card owner,paths,
    ⟨matchOp,who,q⟩,writer,pos,document,declared.trans kind,declared.trans matchOp.kind,?_⟩
  change predict _ _ _ = some call.inv.ops at price
  simp [predicted,receipt.request,price,receipt.inside]

theorem argument {slot : String} {v : Operand n}
    (w : Witness env t i c site b o) (card : c ∈ book)
    (live : i < (env.model.word t).length) (mem : (slot,v) ∈ fields o)
    (zero : β) (source : String → β) :
    ∃ expr, (slot,expr) ∈ b.write.args ∧
      (slot,source expr) ∈ (AssetBinding.schema (AssetTrace.kind o.action)).zip (expected c zero source) ∧
      ∀ f, read (CodeScoped.isolate env t f) t i b slot = some v := by
  have named := CodeApproval.member mem
  rw [← w.ledger] at named
  have len := List.all_eq_true.mp CodeC10Catalog.sizes.2.2 c card
  have full : (AssetBinding.schema c.op).length = c.terms.length := (eq_of_beq len).symm
  have args : b.write.args.map Prod.fst = AssetBinding.schema c.op := by
    rw [← w.write]
    exact List.map_fst_zip (Nat.le_of_eq full)
  rw [← args] at named
  obtain ⟨⟨_,expr⟩,seen,rfl⟩ := List.mem_map.mp named
  refine ⟨expr,seen,?_,fun f => ?_⟩
  · rw [← w.ledger,expected,CodeApproval.zipped _ _ _ _ full]
    rw [← w.write] at seen
    exact List.mem_map.mpr ⟨_,seen,rfl⟩
  · rw [← CodeScoped.same f live]
    exact CodeJournal.predictedField w.matched w.prediction mem

end SoraSwap.CodeC10Receipt

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeJournal
import SoraSwap.SourceScope

/-!
Compute the operands for one audited position using the projection for
that signed request. Keep identities, indexed reads and result disclosure
separate. The final arguments themselves are visible to the host.
-/
namespace SoraSwap.CodeScoped
open SourceScope (Defaults selected restrict)
open SourceBatch (Inputs Tick)
open SourceAudit (Reviewed fromModel)
open CodeJournal (Witness Interprets read predicted)
open AssetBinding (Binding)
open AssetIntent (Ticket)
open AssetOperands (Operand fields)
open CodePolicy (Loaded)
open CodeCatalog (Card)
open CodeTargets (Hash Directory)
open MultiSigner (Step Row journal)
open CodeDelivery (Preserves Opening Reads Sale observe)

variable {α β : Type} {n i : Nat} {env : Inputs n} {t : Ticket} {b : Binding}
  {x : Loaded} {c : Card} {site : AssetPath.Site} {o : Ledger.Op n}

def isolate (env : Inputs n) (t : Ticket) (f : Defaults n) :=
  restrict env [(t.key,t.request)] f

theorem same (f : Defaults n) (live : i < (env.model.word t).length)
    (b : Binding) (slot : String) :
    read env t i b slot = read (isolate env t f) t i b slot := by
  have used : selected [(t.key,t.request)] t := List.mem_cons_self
  have agrees := SourceScope.retained used live
  have price : predicted env t i = predicted (isolate env t f) t i := by
    unfold predicted isolate
    rw [SourceScope.predict_eq env f (ks := [(t.key,t.request)]) used]
  have cost : SourceWrite.quantity env.resolve t i b =
      SourceWrite.quantity (isolate env t f).resolve t i b := funext (SourceReads.amount agrees b)
  have actor : SourceWrite.principal env.resolve t i b slot =
      SourceWrite.principal (isolate env t f).resolve t i b slot := SourceReads.operands agrees b slot
  simp only [CodeJournal.read,price,cost,actor]

theorem delivered (w : Witness env t i x c site b o) (live : i < (env.model.word t).length)
    {machine : CodeSelection.Algebra α} {host : CodePublish.Primitives α}
    {view : α → β} {source : String → β} {decode : β → Option (Operand n)}
    (reads : Reads x.file machine view source) (prior : Opening c machine view source)
    (sale : Sale c host view source) (keep : Preserves c machine host view)
    (f : Defaults n) (meaning : Interprets (isolate env t f) t i b source decode) :
    ∃ frame, observe x.file c machine host view = some frame ∧
      ∀ slot v, (slot,v) ∈ fields o →
        ∃ expr, (slot,expr) ∈ b.write.args ∧
          (slot,source expr) ∈ (AssetBinding.schema (AssetTrace.kind o.action)).zip frame ∧
          decode (source expr) = some v :=
  CodeJournal.delivered w reads prior sale keep fun pair mem v hit =>
    meaning pair mem v (by rwa [← same f live])

variable {p : SignerTimeline.Population} {xs : List (Step p n)} {d : PostedHistory.Policy n}
  {m : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)} {s : Ledger.State n}
  {before after : List (Row n)} {row : Row n} {files : List Loaded}
  {hash : Hash} {dir : Directory}

theorem receipt (code : CodeOrigins.Result files m.entries hash dir)
    (functions : m.functions = AssetBindings.all) (ok : Reviewed d m ticks s xs)
    (split : journal s xs = before ++ row :: after) :
    ∃ t : Ticket, ∃ req x c site b i, row.tag = some (t.key,req) ∧ t.request = req.val ∧
      (∀ j, ¬ SignerTimeline.Before (MultiSigner.events xs) j (.key t.key)) ∧
      x ∈ files ∧ i < (m.word t).length ∧
      Witness (fromModel d m ticks) t i x c site b row.op ∧
      ∀ (f : Defaults n) slot v, (slot,v) ∈ fields row.op →
        read (isolate (fromModel d m ticks) t f) t i b slot = some v := by
  obtain ⟨_,_,_,left,_,_,_,_,a,req,paid,prior,site,_,b,cut,index,_,_,image,mem,card,w⟩ :=
    CodeJournal.locate code functions ok split
  have live : left.length < (m.word a.ticket).length := by rw [cut]; simp; omega
  refine ⟨a.ticket,req,image,card,site,b,left.length,paid.identified,paid.request,
    paid.protectedKey,mem,live,w,?_⟩
  intro f slot v field
  rw [← same f (env := fromModel d m ticks) live]
  exact CodeJournal.values w field

end SoraSwap.CodeScoped

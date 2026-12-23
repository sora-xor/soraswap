/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Settlement

/-!
C10 capture to Iroha handler execution. There is no supplied event list
or success certificate for individual calls. Handler rows, authorities,
principal events and balance corrections follow from running the program
on the suffix retained by the host.
-/
namespace SoraSwap.NativeC10Audit
open NativeC10Routing (Domains rules actor)
open NativeC10Handlers (Handled)
open NativeC10Settlement (Settlement reconcile)
open NativeC10Host (consistent)
open NativeScale (Layout Matches)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10HostQueue (Input Effect State Pricing change project)
open CodeC10HostBatch (prepared run)
open CodeC10HostLimits (suffix)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Run Checked Literals ops)

variable {n : Nat} {m : Layout n} {d : Domains} {w v : Store}
  {cs : List Call} {rs : List Row} {es : List (Effect n)}
  {opening final : Ledger.State n} {os : List (Ledger.Op n)}

theorem settled (h : Handled m d w es cs rs v)
    (layout : ∀ e ∈ es, consistent m e.instruction)
    (log : (es.mapM fun e => project e.instruction) = some os)
    (ledger : CodePublicLog.replay opening os = some final)
    (prior : Matches m opening w.numeric.ledger) (aligned : NativePolicy.Aligned m opening w) :
    Settlement m w v final os rs := by
  obtain ⟨_,standard,_,events⟩ := h.exact
  have mapped := NativeC10Host.ordered layout log
  exact reconcile prior aligned ledger h.executed standard (Option.some.inj (mapped.symm.trans events))

structure Prefixes (m : Layout n) (d : Domains) (w v : Store)
    (opening final : Ledger.State n) (es : List (Effect n)) (os : List (Ledger.Op n))
    (cs : List Call) (rs : List Row) : Prop where
  all : Handled m d w es cs rs v
  endState : Settlement m w v final os rs
  cut : ∀ before after, es = before ++ after →
    ∃ mid ledger left right pre post early late, cs = pre ++ post ∧ rs = early ++ late ∧
      os = left ++ right ∧ Handled m d w before pre early mid ∧
      Handled m d mid after post late v ∧
      CodePublicLog.replay opening left = some ledger ∧
      CodePublicLog.replay ledger right = some final ∧ Settlement m w mid ledger left early

theorem prefixes (h : Handled m d w es cs rs v)
    (layout : ∀ e ∈ es, consistent m e.instruction)
    (log : (es.mapM fun e => project e.instruction) = some os)
    (ledger : CodePublicLog.replay opening os = some final)
    (prior : Matches m opening w.numeric.ledger) (aligned : NativePolicy.Aligned m opening w) :
    Prefixes m d w v opening final es os cs rs := by
  refine ⟨h,settled h layout log ledger prior aligned,?_⟩
  intro before after split
  obtain ⟨mid,pre,post,early,late,cuts,order,first,last⟩ := h.boundary split
  subst es
  simp [List.mapM_append,Option.bind_eq_some_iff] at log
  obtain ⟨left,beginning,right,_,rfl⟩ := log
  obtain ⟨book,head,tail⟩ := NativeC10Host.initialRun ledger
  exact ⟨mid,book,left,right,pre,post,early,late,cuts,order,rfl,first,last,head,tail,
    settled first (fun e mem => layout _ (List.mem_append_left _ mem)) beginning head prior aligned⟩

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n CodeC10HostFrame.Word} {xs : List (Input n)} {s t : State n}
  {gs : List Nat} {fees : Pricing n} {query : Option Catalog}

/-- The image coverage proof generates the host refinement. Only the
appended instructions require layout and routing checks. The posted
result uses the actual numeric and registry program, including admission. -/
theorem checked (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (sent : run query fees s xs = some (t,gs))
    (layout : ∀ row ∈ suffix s t, consistent m row.instruction)
    (policy : NativeC10Handlers.ready m (rules w) (suffix s t))
    (start : w.consistent)
    (prior : Matches m r.s w.numeric.ledger) (aligned : NativePolicy.Aligned m r.s w)
    (posted : NativeC10Handlers.apply m d w (suffix s t) = some v) :
    ∃ cs rs, Prefixes m d w v r.s (MultiSigner.ledger r.s r.xs)
      (suffix s t) (ops r) cs rs ∧ v.consistent ∧
      rs.map Row.actor = xs.map (fun i => Iroha.AccountId.mk
        (CodeC10HostQueue.stamp i.origin).authority) := by
  obtain ⟨cs,rs,issued⟩ := NativeC10Handlers.applied start posted policy
  obtain ⟨_,proj,post⟩ := CodeC10HostAudit.refinement ok query fees h events ready valid
  have exactRows : suffix s t = CodeC10HostBatch.effects xs (ops r) := by
    rw [suffix,(post _ _ sent).2.1,List.drop_left]
  rw [← exactRows] at proj
  refine ⟨cs,rs,prefixes issued layout proj (CodePublicLog.posted _ _) prior aligned,
    issued.executed.consistent start,?_⟩
  have tags := (CodeC10HostPrivacy.representation (CodeC10HostAudit.recording ok h events)).1
  rw [issued.exact.2.2.1,exactRows]
  have eq := congrArg (List.map (fun id => Iroha.AccountId.mk id.authority)) tags
  simp only [List.map_map,Function.comp_def,CodeC10HostPrivacy.stamps] at eq
  exact eq

end SoraSwap.NativeC10Audit

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVisible
import SoraSwap.CodeScoped

/-!
A locally signed call supplies the direct parameters and the authority.
The remaining values come from the scoped readers. Parameter forwarding
and the authority classification are checked at the compiled location.
-/
namespace SoraSwap.CodeValueReceipt
open CodeResolved (Dependency binding signature linked fallback dependencies)
open CodeRecipes (Job Goal)
open CodeCatalog (Card)
open CodePolicy (Loaded)
open CodeVisible (Execution)
open CodeJournal (Witness)
open AssetOperands (Operand fields)
open AssetBinding (Binding schema)
open AssetIntent (Ticket)
open CodeDelivery (observe)
open CodeTargets (Hash Directory)
open SourceBatch (Inputs Tick)
open SourceScope (Defaults)
open SourceAudit (Reviewed fromModel)
open MultiSigner (Step Row journal)

variable {n i : Nat} {x : Loaded} {files : List Loaded} {c : Card} {j : Job} {g : Goal}
  {found : Nat → Bool} {env : Inputs n} {t : Ticket} {b : Binding} {site : AssetPath.Site}
  {o : Ledger.Op n} {α : Type} {a : CodeSelection.Algebra α} {host : CodePublish.Primitives α}
  {view : α → String} {meaning : Dependency → String} {ds : List Dependency}

theorem pair {slot : String} {slots : List String} (mem : slot ∈ slots)
    (size : slots.length ≤ ds.length) (read : Dependency → String) :
    ∃ d, (slot,d) ∈ slots.zip ds ∧ (slot,read d) ∈ slots.zip (ds.map read) := by
  induction slots generalizing ds with
  | nil => contradiction
  | cons name more ih =>
    cases ds with
    | nil => simp at size
    | cons d tail =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at size
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨d,List.mem_cons_self,List.mem_cons_self⟩
      obtain ⟨u,left,right⟩ := ih inside size
      exact ⟨u,List.mem_cons_of_mem _ left,List.mem_cons_of_mem _ right⟩

def remaining (j : Job) (slot : String) : Dependency → Bool
  | .param _ => false
  | .authority => fallback j slot
  | _ => true

/-- Direct ticket fields are interpreted as their signed text. For the
    other inputs require agreement with the single-request projection. -/
structure Linked (env : Inputs n) (t : Ticket) (i : Nat) (b : Binding) (j : Job) (c : Card)
    (ds : List Dependency) (meaning : Dependency → String) (f : Defaults n) : Prop where
  localBinding : binding j c = some b
  abi : t.signature = signature j
  argument : ∀ slot p, (slot,.param p) ∈ (schema c.op).zip ds →
    ∀ raw, t.args.lookup p.key = some raw → meaning (.param p) = raw
  signer : ∀ slot, (slot,.authority) ∈ (schema c.op).zip ds →
    ∀ raw, t.fields "authority" = some raw → meaning .authority = raw
  other : ∀ slot d, (slot,d) ∈ (schema c.op).zip ds → remaining j slot d = true →
    ∀ value, CodeJournal.read (CodeScoped.isolate env t f) t i b slot = some value →
      value.means env.resolve (meaning d)

variable {f : Defaults n} {slot : String} {d : Dependency} {v : Operand n}

theorem field (w : Witness env t i x c site b o) (live : i < (env.model.word t).length)
    (inputs : Linked env t i b j c ds meaning f)
    (present : (slot,v) ∈ fields o) (used : (slot,d) ∈ (schema c.op).zip ds)
    (link : linked j b (slot,d) = true) : v.means env.resolve (meaning d) := by
  by_cases external : remaining j slot d = true
  · exact inputs.other _ _ used external _ ((CodeScoped.same f live b slot).symm.trans (CodeJournal.values w present))
  cases d with
  | param p =>
    have ref : AssetOperands.reference t.signature b slot = some p.key := by
      rw [inputs.abi]
      exact beq_iff_eq.mp link
    obtain ⟨_,raw,read,means⟩ :=
      w.selected.matched.matched.parameters _ _ present _ (AssetOperands.reference_iff.mp ref)
    rwa [inputs.argument slot p used raw read]
  | authority =>
    have actor : AssetOperands.rootAuthority b slot = true := by
      exact (Bool.or_eq_true_iff.mp link).resolve_right external
    obtain ⟨account,rfl,h⟩ :=
      w.selected.matched.matched.authority _ _ present (AssetOperands.rootAuthority_iff.mp actor)
    obtain ⟨raw,hit,accountHit⟩ := Option.bind_eq_some_iff.mp h
    rw [inputs.signer slot used _ hit]
    exact accountHit
  | _ => exact False.elim (external rfl)

theorem delivered (users : CodeUser.All files) (mem : x ∈ files)
    (w : Witness env t i x c site b o) (live : i < (env.model.word t).length)
    (e : Execution x c j found g a host view meaning)
    (input : ∀ ds, dependencies j g c = some ds → Linked env t i b j c ds meaning f) :
    ∃ frame, observe x.file c a host view = some frame ∧
      ∀ slot v, (slot,v) ∈ fields o → ∃ raw, (slot,raw) ∈ (schema c.op).zip frame ∧
        v.means env.resolve raw := by
  obtain ⟨deps,hit,delivered⟩ := CodeVisible.delivered users mem e
  have agreement := input _ hit
  have matched := e.site.links
  simp only [CodeResolved.aligned,agreement.localBinding,hit,Option.any_some,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at matched
  refine ⟨_,delivered,?_⟩
  intro name value present
  have used := CodeApproval.member present
  rw [← w.selected.ledger] at used
  obtain ⟨dep,listed,seen⟩ := pair used matched.2.1 meaning
  exact ⟨_,seen,field w live agreement present listed (matched.2.2 _ listed)⟩

variable {p : SignerTimeline.Population} {xs : List (Step p n)} {policy : PostedHistory.Policy n}
  {model : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)} {s : Ledger.State n}
  {before after : List (Row n)} {row : Row n} {hash : Hash} {dir : Directory}

theorem receipt (code : CodeOrigins.Result files model.entries hash dir)
    (functions : model.functions = AssetBindings.all) (ok : Reviewed policy model ticks s xs)
    (split : journal s xs = before ++ row :: after)
    (track : CodeTrack.All files) (paths : CodeWalk.All files) (data : CodeData.All files)
    (ranks : CodeRanks.All files) (users : CodeUser.All files) :
    ∃ t : Ticket, ∃ req x c site b i, row.tag = some (t.key,req) ∧ t.request = req.val ∧
      (∀ h, ¬ SignerTimeline.Before (MultiSigner.events xs) h (.key t.key)) ∧
      x ∈ files ∧ i < (model.word t).length ∧
      Witness (fromModel policy model ticks) t i x c site b row.op ∧
      (c ∈ CodeRecipes.projected → ∃ j, ∀ found, ∃ g, CodeResolved.Site x c j found g ∧
        ∀ (α : Type) (a : CodeSelection.Algebra α) host view meaning,
          Execution x c j found g a host view meaning →
          ∀ f, (∀ ds, dependencies j g c = some ds →
            Linked (fromModel policy model ticks) t i b j c ds meaning f) →
          ∃ frame, observe x.file c a host view = some frame ∧
            ∀ slot v, (slot,v) ∈ fields row.op → ∃ raw,
              (slot,raw) ∈ (schema c.op).zip frame ∧ v.means (fromModel policy model ticks).resolve raw) := by
  obtain ⟨ticket,req,image,card,place,bind,pos,tag,request,key,mem,live,w,_⟩ :=
    CodeScoped.receipt code functions ok split
  refine ⟨ticket,req,image,card,place,bind,pos,tag,request,key,mem,live,w,?_⟩
  intro covered
  obtain ⟨job,all⟩ := CodeResolved.resolve track paths data ranks mem w.selected.site covered
  refine ⟨job,fun present => ?_⟩
  obtain ⟨goal,selected⟩ := all present
  exact ⟨goal,selected,fun _ _ _ _ _ e _ linked => delivered users mem w live e linked⟩

end SoraSwap.CodeValueReceipt

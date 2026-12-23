/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchPrivacy

/-!
Two private snapshots can differ outside the data retained per request.
Unindexed state, identifier resolvers and public source configuration stay
fixed. Equality of the optional results covers refusals at every stage.
-/
namespace SoraSwap.BranchScope
open BranchPrivacy (restrict report)
open BranchHistory (read replay)
open BranchReceipt (Frames calculate)
open SiteCandidates (Context)
open SiteScope (selected reachable)
open SourceScope (Defaults)
open RequestBook (Ticket)
open Ledger (State Asset)

variable {n : Nat} {x y : Context n} {fs gs : Frames n} {k : Ticket} {ks : List Ticket}

/-- Replacing both indexed tables leaves precisely the shared resolver fields to compare. -/
def Shared (x y : Context n) :=
  x.network = y.network ∧ x.entries = y.entries ∧ x.table = y.table ∧
  x.functions = y.functions ∧ AmountPrivacy.replace x.resolve y.resolve = y.resolve

def Retained (x y : Context n) (k : Ticket) :=
  SourceDirectory.Agree x.users y.users k.1 k.2 ∧
  ∀ t, selected k.1 k.2 t = true →
    ((SwapIntent.route t.signature.root).isSome → x.pool t = y.pool t) ∧
    ((N3xIntent.route t.signature.root).isSome → x.hub t = y.hub t) ∧
    (t.signature.root = AmountRoute.root → x.tick t = y.tick t) ∧
    ∀ i, reachable t.signature.root i = true → AmountPrivacy.Agrees x.resolve y.resolve t i

def Agrees (x y : Context n) (fs gs : Frames n) (ks : List Ticket) :=
  Shared x y ∧ ∀ k ∈ ks, fs k = gs k ∧ Retained x y k

theorem restricted (shared : Shared x y) (same : Retained x y k) (d : Defaults n) :
    restrict x k d = restrict y k d := by
  obtain ⟨network,entries,table,functions,base⟩ := shared
  obtain ⟨⟨account,target⟩,kept⟩ := same
  have directory : SourceDirectory.directory x.users [k] = SourceDirectory.directory y.users [k] := by
    funext j
    simp [SourceDirectory.directory,funext_iff]
    constructor
    · exact ite_congr rfl (fun eq => eq ▸ account) (fun _ => rfl)
    intro a
    apply ite_congr rfl _ (fun _ => rfl)
    rintro ⟨rfl,h⟩
    exact target a h
  have res : SiteScope.trim x.resolve k.1 k.2 = SiteScope.trim y.resolve k.1 k.2 := by
    have aux := congrArg (fun r => SiteScope.trim r k.1 k.2) base
    refine Eq.trans ?_ aux
    simp [AmountPrivacy.replace,SiteScope.trim,funext_iff,SiteScope.keep]
    constructor
    · intro t a name i
      apply ite_congr rfl _ (fun _ => rfl)
      rintro ⟨⟨hit,rfl⟩,pos⟩
      exact ((kept t hit).2.2.2 i pos).2 name
    intro t a name key i
    apply ite_congr rfl _ (fun _ => rfl)
    rintro ⟨⟨hit,rfl⟩,pos⟩
    exact ((kept t hit).2.2.2 i pos).1 name key
  have trimmed : AmountPrivacy.replace x.resolve (SiteScope.trim x.resolve k.1 k.2) =
      AmountPrivacy.replace y.resolve (SiteScope.trim y.resolve k.1 k.2) := res
  simp only [restrict,SiteScope.isolate,network,directory,trimmed,entries,table,functions,
    Context.mk.injEq,true_and,funext_iff,Bool.and_eq_true,beq_iff_eq]
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · exact ite_congr rfl (fun h => (kept t h.1).1 h.2) (fun _ => rfl)
  · exact ite_congr rfl (fun h => (kept t h.1).2.1 h.2) (fun _ => rfl)
  exact ite_congr rfl (fun h => (kept t h.1).2.2.1 h.2) (fun _ => rfl)

theorem restricted_iff (d : Defaults n) :
    restrict x k d = restrict y k d ↔ Shared x y ∧ Retained x y k := by
  refine ⟨fun eq => ?_,fun h => restricted h.1 h.2 d⟩
  have field {α : Type} (f : Context n → α) := congrArg f eq
  refine ⟨⟨field Context.network,field Context.entries,field Context.table,field Context.functions,
    field (fun e => AmountPrivacy.replace e.resolve y.resolve)⟩,
    ?_,fun t used => ?_⟩
  · have dir := field (fun e => e.users k.1)
    simp [restrict,SiteScope.isolate,SourceDirectory.directory,funext_iff] at dir
    exact ⟨dir.1,fun a h => by simpa [h] using dir.2 a⟩
  refine ⟨fun swap => ?_,fun hub => ?_,fun tick => ?_,fun i pos => ?_⟩
  · simpa [restrict,SiteScope.isolate,used,swap] using field (fun e => e.pool t)
  · simpa [restrict,SiteScope.isolate,used,hub] using field (fun e => e.hub t)
  · simpa [restrict,SiteScope.isolate,used,tick] using field (fun e => e.tick t)
  constructor
  · intro name key
    simpa [restrict,SiteScope.isolate,AmountPrivacy.replace,SiteScope.trim,SiteScope.keep,used,pos]
      using field (fun e => e.resolve.storage.amountAt t t.address name key i)
  intro name
  simpa [restrict,SiteScope.isolate,AmountPrivacy.replace,SiteScope.trim,SiteScope.keep,used,pos]
    using field (fun e => e.resolve.storage.observed t t.address name i)

theorem one (c : PathCounts.Checked x.entries x.table) (same : Agrees x y fs gs ks)
    (hit : k ∈ ks) : calculate x k (fs k) = calculate y k (gs k) := by
  obtain ⟨frame,kept⟩ := same.2 k hit
  have cy : PathCounts.Checked y.entries y.table := by
    rw [← same.1.2.1,← same.1.2.2.1]
    exact c
  -- A common fallback can always be taken from the total quote functions.
  -- Its argument is only a witness of inhabitation and never enters the history.
  let witness : AssetIntent.Ticket := ⟨k.1,k.2,"","","",⟨"",[]⟩,[]⟩
  let d : Defaults n := ⟨x.pool witness,x.hub witness⟩
  rw [← BranchPrivacy.one c k d,restricted same.1 kept d,frame,BranchPrivacy.one cy]

theorem read_eq (c : PathCounts.Checked x.entries x.table) (same : Agrees x y fs gs ks) :
    read x fs ks = read y gs ks := by
  have every {α : Type} (u v : Ticket → Option α) (keys : List Ticket)
      (h : ∀ j ∈ keys, u j = v j) : keys.mapM u = keys.mapM v := by
    induction keys with
    | nil => rfl
    | cons k rest ih =>
      rw [List.mapM_cons,List.mapM_cons,h k List.mem_cons_self,
        ih (fun j hit => h j (List.mem_cons_of_mem _ hit))]
  unfold BranchHistory.read
  exact ite_congr rfl (fun _ => every _ _ ks (fun _ hit => one c same hit)) (fun _ => rfl)

theorem replay_eq (c : PathCounts.Checked x.entries x.table) (same : Agrees x y fs gs ks)
    (s : State n) : replay x fs s ks = replay y gs s ks := by
  rw [replay,replay,read_eq c same]

theorem report_eq (c : PathCounts.Checked x.entries x.table) (same : Agrees x y fs gs ks)
    (f g : Ticket → Defaults n) (w : Fin n) (a : Asset) (opening : Nat) :
    report x fs f w a opening ks = report y gs g w a opening ks := by
  have cy : PathCounts.Checked y.entries y.table := by
    rw [← same.1.2.1,← same.1.2.2.1]
    exact c
  rw [BranchPrivacy.result c,BranchPrivacy.result cy,read_eq c same]

end SoraSwap.BranchScope

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchScope

/-!
Masking a request preserves candidate order, including the first occurrence
kept during deduplication. For the indexed tick reader, the search result
is the list of a single optional batch.
-/
namespace SoraSwap.BranchOrder
open SiteCandidates (Context candidates search price)
open AssetPath (Rule Runs Site)
open AssetAlignment (align)
open BranchPrivacy (restrict)
open BranchScope (Shared Retained)
open SiteScope (selected reachable)
open SourceScope (Defaults)
open RequestBook (Ticket)

variable {n : Nat} {e y : Context n} {k : Ticket} {t : AssetIntent.Ticket} {r : Rule}

theorem perRule (c : PathCounts.Checked e.entries e.table) (f : Defaults n)
    (used : selected k.1 k.2 t = true) (mem : r ∈ e.table) (named : r.entry.name = t.signature.root) :
    search e t r = search (restrict e k f) t r := by
  let x := restrict e k f
  have word (w : List Site) (path : Runs r.entry.name r.body w) :
      price e t w = price x t w ∧ align e.functions e.resolve t w = align x.functions x.resolve t w := by
    have all (i : Nat) (lt : i < w.length) : reachable t.signature.root i = true := by
      rw [← named]
      exact (SiteScope.position c mem).mpr ⟨w,path,lt⟩
    exact ⟨SiteScope.cost f used all,AmountPrivacy.align (τ := SiteScope.trim e.resolve k.1 k.2)
      (fun i lt => SiteScope.retained used (all i lt))⟩
  change search e t r = search x t r
  by_cases tick : t.signature.root = AmountRoute.root
  · simp only [search,ite_eq_left tick]
    apply congrArg Option.toList
    apply Option.ext
    intro ops
    have hit : ops ∈ search e t r ↔ ops ∈ search x t r := by
      rw [SiteCandidates.search_iff,SiteCandidates.search_iff]
      apply exists_congr
      intro w
      apply and_congr_right
      intro path
      rw [(word w path).1,(word w path).2]
    simpa only [search,ite_eq_left tick,Option.mem_toList] using hit
  have orderedMap {α β : Type} {ws : List α} {a b : α → Option β}
      (eq : ∀ w ∈ ws, a w = b w) : ws.filterMap a = ws.filterMap b := by
    simpa only [List.filterMap_map,Function.id_comp] using
      congrArg (List.filterMap id) (List.map_congr_left eq)
  simp only [search,ite_eq_right tick]
  apply orderedMap
  intro w hit
  obtain ⟨quoted,aligned⟩ := word w ((SiteMachine.words_iff ..).mp hit)
  rw [quoted,aligned]

theorem ordered (c : PathCounts.Checked e.entries e.table) (k : Ticket) (f : Defaults n) :
    candidates e k.1 k.2 = candidates (restrict e k f) k.1 k.2 := by
  let x := restrict e k f
  have agree : SourceDirectory.Agree e.users x.users k.1 k.2 :=
    SourceDirectory.retains e.users (show (k.1,k.2) ∈ [k] from List.mem_cons_self)
  change candidates e k.1 k.2 = candidates x k.1 k.2
  unfold candidates
  rw [← SourceDirectory.same agree]
  cases restored : WriterBody.restore e.users k.1 k.2 with
  | none => rfl
  | some t =>
    obtain ⟨key,req,atTarget⟩ := SourceDirectory.recovered restored
    have used : selected k.1 k.2 t = true := decide_eq_true ⟨key,req⟩
    have auth : (e.users t.key).account = (x.users t.key).account := key.symm ▸ agree.1
    have res : (e.users t.key).resolve t.address = (x.users t.key).resolve t.address := by
      rw [key]
      exact agree.2 _ atTarget
    have valid : t.check e.network e.users AssetSignatures.all =
        t.check x.network x.users AssetSignatures.all := by
      simp only [AssetIntent.Ticket.check,auth,res]
      rfl
    simp only [valid,List.flatMap_def,show x.table = e.table from rfl]
    apply ite_congr rfl _ (fun _ => rfl)
    intro _
    apply congrArg List.eraseDups
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r mem
    exact ite_congr rfl (perRule c f used mem) (fun _ => rfl)

theorem same (c : PathCounts.Checked e.entries e.table) (shared : Shared e y) (kept : Retained e y k) :
    candidates e k.1 k.2 = candidates y k.1 k.2 := by
  have cy : PathCounts.Checked y.entries y.table := by
    rw [← shared.2.1,← shared.2.2.1]
    exact c
  cases found : WriterBody.restore e.users k.1 k.2 with
  | none => simp only [candidates,← SourceDirectory.same kept.1,found]
  | some t =>
    let f : Defaults n := ⟨e.pool t,e.hub t⟩
    rw [ordered c k f,ordered cy k f,BranchScope.restricted shared kept]

end SoraSwap.BranchOrder

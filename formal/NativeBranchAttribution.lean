/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchStream

/-! At every actual request prefix, include the correct principal
event offset. If it is the only compatible cut, identify the native
ledger at every physical boundary with that many principal events. -/
namespace SoraSwap.NativeBranchAttribution
open NativeBranchStream (log flat Certificate)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativeContinuity (Window)
open NativeShared (Limit)
open NativeCompact (Record)
open NativeEffects (trace)
open NativePhysicalTrace (relevant)
open PostedHistory (Policy posted Batch)
open SourceBatch (Inputs)
open SiteCandidates (forget Context)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open SiteJournal (payments)
open SourceReplay (requests)
open SourceStatement (actual project finish Statement)
open BranchPartition (Compatible)
open Ledger (Op Asset)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {d : Policy n} {window : Window n} {env : Inputs n}
    {s : Ledger.State n} {xs l r : List (Step p n)} {m : Layout n} {w z : Store}
    {out : Record} {limits : List (Limit n)} {tape code : List Nat}

def length (s : Ledger.State n) (xs : List (Step p n)) := (payments s xs).flatten.length

def offsets (m : Layout n) (e : Context n) (ks : List RequestBook.Ticket)
    (events : List LedgerEvent) (i : Nat) :=
  BranchCuts.offsets m.event e ks (events.filter relevant) i

theorem firstPart (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) :
    (requests s l).length ≤ (requests s xs).length ∧
    (payments s xs).take (requests s l).length = payments s l := by
  have first := (base.cuts l r cut).1.paid
  have eq := (BranchTape.size (BranchTape.replay_iff.mp first.exact).1).2
  have left := (BranchTape.size (BranchTape.replay_iff.mp base.exact.exact).1).2
  have groups : payments s xs = payments s l ++ payments (ledger s l) r := by
    rw [cut,payments,PostedHistory.append,List.map_append]; rfl
  rw [← eq,← left,groups,List.take_left]
  simp

theorem possible (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) :
    length s l ∈ offsets m (forget env) (requests s xs) (log out) (requests s l).length := by
  obtain ⟨le,seen⟩ := firstPart base cut
  exact BranchCuts.member.mpr ⟨le,_,NativeBranchStream.compatible base,by rw [seen]; rfl⟩

theorem physical (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) {front back : List LedgerEvent} (observed : log out = front ++ back)
    (atCut : (front.filter relevant).length = length s l) :
    ∃ u, Iroha.replay front w.numeric.ledger = .ok u ∧
      Iroha.replay back u = .ok z.numeric.ledger ∧ Matches m (ledger s l) u ∧
      (Ledger.Backed s → Ledger.Backed (ledger s l)) ∧
      front.filter relevant = (payments s l).flatten.map m.event := by
  let fallback : RequestBook.Ticket → SourceScope.Defaults n := fun k =>
    let t : AssetIntent.Ticket := ⟨k.1,k.2,"","","",⟨"",[]⟩,[]⟩
    ⟨window.venue t,window.basket t⟩
  have evidence := (base.original fallback).physical
  obtain ⟨mid,u,h⟩ := evidence.cuts _ evidence.batches front back observed
  have same : ((posted s xs).flatMap Batch.ops).take (front.filter relevant).length =
      (payments s l).flatten := by
    have eq := (firstPart base cut).2
    change (payments s xs).flatten.take _ = _
    rw [atCut,length,← eq,BranchCuts.take]
  have prior := h.before
  have order := h.order
  rw [same] at prior order
  have postedBefore := (BranchTape.replay_iff.mp (base.cuts l r cut).1.paid.exact).2
  cases Option.some.inj (postedBefore.symm.trans prior)
  exact ⟨u,h.prior,h.remaining,h.matched,h.backing,order⟩

theorem unique (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) {i : Nat}
    (fixed : offsets m (forget env) (requests s xs) (log out) (requests s l).length = [i]) :
    i = length s l ∧
    ∀ front back, log out = front ++ back → (front.filter relevant).length = i →
      ∃ u, Iroha.replay front w.numeric.ledger = .ok u ∧
        Iroha.replay back u = .ok z.numeric.ledger ∧ Matches m (ledger s l) u ∧
        (Ledger.Backed s → Ledger.Backed (ledger s l)) ∧
        front.filter relevant = (payments s l).flatten.map m.event := by
  have member := possible base cut
  rw [fixed,List.mem_singleton] at member
  exact ⟨member.symm,fun _ _ eq count => physical base cut eq (count.trans member.symm)⟩

end SoraSwap.NativeBranchAttribution


/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchPrivacy
import SoraSwap.SiteBudget

/-!
Specialize the mixed reconstruction to the generated writer tables.
The code receives no proposed journal, source word or approvals. The
proof uses the signed audit and the product checks to identify the
actual payments. No statement grants access to its own contents.
-/
namespace SoraSwap.BranchCertificate
open AssetAccess (Entry Reach)
open AssetPath (Rule Live)
open BranchDirect (Ready direct)
open BranchReceipt (Frames)
open BranchHistory (read replay Consistent)
open BranchPrivacy (report)
open SiteCandidates (forget)
open SourceBatch (Inputs Tick)
open SourceAudit (Reviewed fromModel)
open SourceReplay (requests)
open SourceStatement (actual)
open SiteJournal (payments)
open SignerTimeline (Population)
open PostedHistory (Policy posted)
open MultiSigner (Step ledger events)
open RequestBook (Ticket)
open SourceScope (Defaults)
open Ledger (State)

variable {n m : Nat} {p q : Population} {s : State n} {t : State m}
  {xs l r : List (Step p n)} {ys : List (Step q m)}
  {d : Policy n} {model : WriterAmounts.Model n} {ticks : AssetIntent.Ticket → Option (Tick n)}
  {frames : Frames n} {env : Inputs n} {other : Inputs m} {gs : Frames m}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}

structure Result (env : Inputs n) (frames : Frames n) (s : State n)
    (xs l : List (Step p n)) : Prop where
  exact : read (forget env) frames (requests s l) = some (payments s l)
  closing : replay (forget env) frames s (requests s l) = some (payments s l,ledger s l)
  totals : ∀ f w a, report (forget env) frames f w a (s.balance a w) (requests s l) =
    some ⟨actual s l w a,(ledger s l).balance a w⟩
  signed : ∀ k ∈ requests s l, ∀ f : Ticket → Defaults n,
    SourceProtection.Origin (SourcePrivate.isolate env f) s xs k ∧ SharedSafety.Protected xs k.1
  budget : ∀ a w, AssetHistory.total a (Ledger.debit w)
    (AssetHistory.journal s (MultiSigner.invocations l)) +
      SiteBounds.total (forget env) a (Ledger.debit w)
        (RequestBook.remaining xs (requests s l)) ≤
      SiteBounds.total (forget env) a (Ledger.debit w) (RequestBook.book xs)

theorem result (ready : Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) (consistent : Consistent frames d (posted s xs))
    (directory : SharedSafety.Coherent (events xs))
    (secure : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (split : xs = l ++ r) :
    Result (fromModel d model ticks) frames s xs l := by
  have close := BranchHistory.prefixResult ready ok consistent split
  have subset : posted s l ⊆ posted s xs := by
    rw [split,PostedHistory.append]
    exact List.subset_append_left _ _
  have rows := (BranchHistory.batch_iff ready (ok.before split)).mpr
    (show Consistent frames d (posted s l) from fun b mem => consistent b (subset mem))
  refine ⟨rows,close,?_,?_,fun a w => SiteBudget.reserved (SourceReplay.every ok split) split a _⟩
  · intro f w a
    rw [BranchPrivacy.result (e := forget (fromModel d model ticks)) ready.counts,
      rows,Option.bind_some,SiteJournal.journal]
    have gross : SourceStatement.project w a
        ((AssetHistory.journal s (MultiSigner.invocations l)).map Prod.snd) = actual s l w a := by
      simp [SourceStatement.project,actual,Accounting.sumFor,AssetHistory.total,Function.comp_def]
    rw [gross,SourceStatement.finish,← SourceStatement.equation]
    simp
  intro k hit f
  have seen : k ∈ requests s xs := by
    obtain ⟨b,mem,tag⟩ := List.mem_filterMap.mp hit
    exact List.mem_filterMap.mpr ⟨b,subset mem,tag⟩
  have origin := SourceProtection.origin directory secure (SourceCertificate.result ok) f seen
  refine ⟨origin,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,guard,_⟩ := origin
  exact guard.privateKey

theorem disclosure {us : List (Step p n)} {vs : List (Step q m)}
    (one : Result env frames s xs us) (two : Result other gs t ys vs)
    (f : Ticket → Defaults n) (g : Ticket → Defaults m) (w : Fin n) (z : Fin m) (a b : Ledger.Asset) :
    report (forget env) frames f w a (s.balance a w) (requests s us) =
      report (forget other) gs g z b (t.balance b z) (requests t vs) ↔
    s.balance a w = t.balance b z ∧ actual s us w a = actual t vs z b := by
  rw [one.totals,two.totals,Option.some.injEq,SourceStatement.Statement.mk.injEq]
  have left := SourceStatement.equation s us w a
  have right := SourceStatement.equation t vs z b
  constructor
  · rintro ⟨gross,closed⟩
    rw [gross,closed] at left
    exact ⟨by omega,gross⟩
  rintro ⟨start,gross⟩
  rw [start,gross] at left
  exact ⟨gross,by omega⟩

structure Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop where
  ready : Ready entries table fs
  covers : ∀ e ∈ entries, (∃ op, Reach e.plan op) →
    (direct e.name = false ↔ ∃ family, BranchFrame.routes.lookup e.name = some family)
  all : ∀ {n : Nat} {p : Population} (d : Policy n) (m : WriterAmounts.Model n)
    (ticks : AssetIntent.Ticket → Option (Tick n)) (s : State n)
    (xs : List (Step p n)) (frames : Frames n),
    m.entries = entries → m.table = table → m.functions = fs →
    Reviewed d m ticks s xs → Consistent frames d (posted s xs) →
    SharedSafety.Coherent (events xs) →
    SharedSafety.accept d.users s xs (WriterAudit.permits d) = true →
    ∀ left right, xs = left ++ right → Result (fromModel d m ticks) frames s xs left

theorem verified (counts : PathCounts.Checked entries table) (live : Live entries table)
    (valid : SourceValidity.Checked entries table fs) (sites : SiteRecovery.Checked entries table fs) :
    Checked entries table fs := by
  refine ⟨⟨counts,valid,sites⟩,fun _ mem write => BranchReceipt.inventory counts live mem write,?_⟩
  intro n p d m ticks s xs frames same paths binding ok consistent directory secure l r split
  subst entries table fs
  exact result ⟨counts,valid,sites⟩ ok consistent directory secure split

end SoraSwap.BranchCertificate

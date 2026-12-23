/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteJournal

/-!
Compare a single wallet's gross paid and received amounts across the
surviving histories. The offline calculation returns only a unanimous
statement. It is a private check, not permission to read a wallet.
-/
namespace SoraSwap.SiteStatement
open SiteCandidates (Context forget)
open SiteReplay (History histories Realizable)
open SiteJournal (payments member)
open SourceStatement (Statement Totals project actual finish)
open SourceBatch (Inputs)
open SourceReplay (Rebuilt requests)
open Ledger (Asset State)
open RequestBook (Ticket)
open MultiSigner (Step ledger events)
open SignerTimeline (Population)

variable {n m : Nat} {p q : Population} {s : State n} {t : State m}
  {env : Inputs n} {other : Inputs m} {e : Context n} {ks : List Ticket}
  {xs l r : List (Step p n)} {ys : List (Step q m)}
  {w : Fin n} {z : Fin m} {a b : Asset} {v : Totals} {out : Statement}

def totals (w : Fin n) (a : Asset) (h : History n) := project w a h.flatten

def unanimous (e : Context n) (s : State n) (ks : List Ticket) (w : Fin n) (a : Asset) :=
  SiteAgreement.single (((histories e s ks).map (totals w a)).eraseDups)

def report (e : Context n) (s : State n) (ks : List Ticket) (w : Fin n) (a : Asset) :=
  (unanimous e s ks w a).bind (finish (s.balance a w))

theorem exact :
    unanimous e s ks w a = some v ↔
      (∃ h, Realizable e s ks h) ∧ ∀ h, Realizable e s ks h → totals w a h = v := by
  rw [unanimous,SiteAgreement.single_iff (SiteMachine.nodup _)]
  simp only [List.mem_eraseDups,List.mem_map,SiteReplay.exact]
  constructor
  · rintro ⟨⟨h,mem,_⟩,same⟩
    exact ⟨⟨h,mem⟩,fun ys ok => same _ ⟨ys,ok,rfl⟩⟩
  rintro ⟨⟨h,mem⟩,same⟩
  refine ⟨⟨h,mem,same h mem⟩,?_⟩
  rintro _ ⟨ys,ok,rfl⟩
  exact same ys ok

theorem posted (s : State n) (xs : List (Step p n)) (w : Fin n) (a : Asset) :
    totals w a (payments s xs) = actual s xs w a := by
  rw [totals,SiteJournal.journal]
  simp [actual,project,Accounting.sumFor,AssetHistory.total,Function.comp_def]

def Agrees (env : Inputs n) (s : State n) (xs : List (Step p n)) (w : Fin n) (a : Asset) :=
  ∀ h, Realizable (forget env) s (requests s xs) h → totals w a h = actual s xs w a

theorem certified (ok : Rebuilt env s xs) :
    report (forget env) s (requests s xs) w a = some out ↔
      Agrees env s xs w a ∧ out = ⟨actual s xs w a,(ledger s xs).balance a w⟩ := by
  rw [report,Option.bind_eq_some_iff]
  have hit := (member ok).1
  have close : finish (s.balance a w) (actual s xs w a) =
      some ⟨actual s xs w a,(ledger s xs).balance a w⟩ := by
    rw [finish,← SourceStatement.equation]
    simp
  constructor
  · rintro ⟨val,all,paid⟩
    have eq := (exact.mp all).2 _ hit
    rw [posted] at eq
    subst val
    exact ⟨(exact.mp all).2,Option.some.inj (paid.symm.trans close)⟩
  rintro ⟨same,rfl⟩
  exact ⟨_,exact.mpr ⟨⟨_,hit⟩,same⟩,close⟩

theorem withheld (ok : Rebuilt env s xs) :
    report (forget env) s (requests s xs) w a = none ↔
      ∃ h, Realizable (forget env) s (requests s xs) h ∧ totals w a h ≠ actual s xs w a := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro miss
    have all : Agrees env s xs w a := fun h seen =>
      Classical.byContradiction fun ne => miss ⟨h,seen,ne⟩
    have hit := (certified ok).mpr ⟨all,rfl⟩
    rw [no] at hit
    contradiction
  rintro ⟨h,seen,ne⟩
  cases yes : report (forget env) s (requests s xs) w a with
  | none => rfl
  | some _ => exact False.elim (ne (((certified ok).mp yes).1 h seen))

theorem disclosure (left : Rebuilt env s xs) (right : Rebuilt other t ys) :
    report (forget env) s (requests s xs) w a = report (forget other) t (requests t ys) z b ↔
    (Agrees env s xs w a ↔ Agrees other t ys z b) ∧
      (Agrees env s xs w a → s.balance a w = t.balance b z ∧ actual s xs w a = actual t ys z b) := by
  have first := SourceStatement.equation s xs w a
  have second := SourceStatement.equation t ys z b
  constructor
  · intro eq
    have same : Agrees env s xs w a ↔ Agrees other t ys z b := by
      constructor
      · intro ok
        exact ((certified right).mp (eq.symm.trans ((certified left).mpr ⟨ok,rfl⟩))).1
      intro ok
      exact ((certified left).mp (eq.trans ((certified right).mpr ⟨ok,rfl⟩))).1
    refine ⟨same,fun ok => ?_⟩
    rw [(certified left).mpr ⟨ok,rfl⟩,(certified right).mpr ⟨same.mp ok,rfl⟩,
      Option.some.injEq,Statement.mk.injEq] at eq
    rw [eq.1,eq.2] at first
    exact ⟨by omega,eq.1⟩
  rintro ⟨same,amounts⟩
  by_cases ok : Agrees env s xs w a
  · obtain ⟨bal,gross⟩ := amounts ok
    rw [bal,gross] at first
    rw [(certified left).mpr ⟨ok,rfl⟩,(certified right).mpr ⟨same.mp ok,rfl⟩,
      Option.some.injEq,Statement.mk.injEq]
    exact ⟨gross,by omega⟩
  apply Option.ext
  intro val
  rw [certified left,certified right]
  simp [ok,mt same.mpr ok]

theorem protectedPrefix {d : PostedHistory.Policy n} {model : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    (ok : SourceAudit.Reviewed d model ticks s xs) (directory : SharedSafety.Coherent (events xs))
    (secure : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (split : xs = l ++ r) (f : Ticket → SourceScope.Defaults n)
    (hit : report (forget (SourceAudit.fromModel d model ticks)) s (requests s l) w a = some out) :
    out = ⟨actual s l w a,(ledger s l).balance a w⟩ ∧
    ∀ k ∈ requests s l, SharedSafety.Protected xs k.1 ∧
      SourceProtection.Origin (SourcePrivate.isolate (SourceAudit.fromModel d model ticks) f) s xs k := by
  refine ⟨((certified (SourceReplay.every ok split)).mp hit).2,?_⟩
  intro k present
  have seen : k ∈ requests s xs := by
    rw [requests,SourceAudit.keys,split,PostedHistory.append,List.filterMap_append]
    exact List.mem_append_left _ present
  have origin := SourceProtection.origin directory secure (SourceCertificate.result ok) f seen
  refine ⟨?_,origin⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,guard,_⟩ := origin
  exact guard.privateKey

end SoraSwap.SiteStatement

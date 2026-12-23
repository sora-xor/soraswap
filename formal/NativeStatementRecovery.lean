/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStatementIdle
import SoraSwap.StatementRetry

/-!
The retrying reader uses the same image-backed wallet check as the
serial reader. Project the schedule into that reader for each delivery.
-/
namespace SoraSwap.NativeStatementRecovery
open SignerTimeline (Population)
open StateRoot (Word)
open AssetAccess (Entry)
open AssetPath (Rule)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeStatementReader (Review Ready Result replies read)
open NativeStatementTicket (Ticket describe spent)
open StatementCommit (Store restore)
open StatementRecovery (Job attempts serve)
open StatementOrder (Eligible)

variable {n : Nat} {p : Population} {v : Review p n}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {book : List Ticket} {used : List Word} {l tail jobs : List Job} {j : Job}

def reader (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry)
    (table : List Rule) (fs : List AssetBinding.Function) (v : Review p n)
    (book : List Ticket) (s : Store) (jobs : List Job) :=
  serve (describe v.base) (read plan files entries table fs v) book s jobs

theorem state :
    (reader plan files entries table fs v book (restore used) jobs).1 =
      restore (spent v.base book used (attempts jobs)) :=
  StatementRecovery.durable ..

/-- This equality also transports the per-row payment proof. The
    serial index counts earlier jobs that reached reservation. -/
theorem projection (split : jobs = l ++ j :: tail) :
    (reader plan files entries table fs v book (restore used) jobs).2[l.length]? =
      if j.phase = .finish then
        (replies plan files entries table fs v book used
          (attempts l ++ j.attempt :: attempts tail))[(attempts l).length]?
      else some none :=
  StatementRecovery.simulate split

def Checked (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (v : Review p n) (z : NativeProgram.Store) (db : StatePoint.Store),
    Ready v z db → ∀ book used l j tail ys,
    let batch := reader plan files entries table fs v book (restore used) (l ++ j :: tail)
    batch.2[l.length]? = some (some ys) ↔
      j.phase = .finish ∧ j.attempt.request.nonce ∉ used ∧
      ¬ Eligible (describe v.base) book (attempts l) j.attempt.request.nonce ∧
      ∃ t os b, batch.1 t.nonce = true ∧
        Result plan files reports ports entries table fs v z db book used
          (attempts l) j.attempt (attempts tail) t os b ys

theorem verified (prior : NativeStatementReader.Checked plan files reports ports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro n p v z db ready book used l j tail ys
  dsimp only
  constructor
  · intro yes
    obtain ⟨done,fresh,first,_⟩ := (StatementSchedule.winner rfl).mp yes
    rw [projection rfl,ite_eq_left done,prior v z db ready] at yes
    obtain ⟨t,os,b,result⟩ := yes
    refine ⟨done,fresh,first,t,os,b,?_,result⟩
    rw [state,restore,decide_eq_true_eq]
    have skipped : j.phase ≠ .before := by simp [done]
    have eq : attempts (l ++ j :: tail) = attempts l ++ j.attempt :: attempts tail := by
      simp [attempts,List.filterMap_append,skipped]
    rw [eq]
    exact result.usedOnce
  rintro ⟨done,_,_,t,os,b,_,result⟩
  rw [projection rfl,ite_eq_left done,prior v z db ready]
  exact ⟨t,os,b,result⟩

open NativeStatementIdle (review venue hub defaults attempt ticket)

def Example (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry)
    (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ c : ImageData.Capture, ImageData.verify plan files c = true →
    c.network = List.replicate 32 171 →
    let v := review c venue hub defaults
    StatementRetry.retry (describe v.base) (read plan files entries table fs v)
      [ticket] [] attempt (some [])

theorem exampleChecked : Example plan files entries table fs := by
  intro c valid net
  let v := review c venue hub defaults
  have ok : StatementPermit.authorize (describe v.base) [ticket] [] attempt = some ticket := by
    have eq := StatementPermit.atAttempt (f := describe v.base) (book := [ticket]) (used := [])
      (l := []) (r := attempt) (tail := [attempt]) rfl
    rw [List.nil_append,NativeStatementIdle.sequence net] at eq
    exact (Option.some.inj eq).symm
  have reply : read plan files entries table fs v ticket = some [] := NativeStatementIdle.empty valid
  dsimp only
  rw [← reply]
  exact StatementRetry.schedules ok

end SoraSwap.NativeStatementRecovery

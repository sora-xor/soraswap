/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletStatement

/-! Compare an offered list directly with each approved interval in order. A failed comparison
is permanent. Even an empty offer requires an approved and selected input. -/
namespace SoraSwap.NativeWalletCheck
open NativeSeries (Settings Block steps requests)
open NativeProgram (Store)
open NativePortfolio (Plan key)
open NativeCompact (Record)
open NativePortfolioProof (events)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (AssetKey LedgerEvent)
open NativeOperation (Receipt)
open NativeWallet (paid received volume)
open NativeWalletMovements (project delta keep)
open FundingPlan (Flow)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection} {b : Plan n}
  {pre post : List LedgerEvent} {e : LedgerEvent} {i : Nat}
  {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

open NativeOperationReadings (stream events_cons)
open NativeWalletSelection (Target select view)
open NativeWalletStatement (release)

variable {k : AssetKey} {t : Target} {ys zs : List Flow}

def consume (k : AssetKey) (pending : Option (List Flow)) (e : LedgerEvent) :=
  if keep k e then
    match pending with
    | some (x :: rest) => if x = delta k e then some rest else none
    | _ => none
  else pending

def scan (k : AssetKey) (os : List Record) (pending : Option (List Flow)) :=
  os.foldl (fun rest o => (stream o).foldl (consume k) rest) pending

def check (d : Settings n) (plans : List (Plan n)) (t : Target)
    (result : Option (List Record)) (ys : List Flow) : Bool :=
  (select d plans t).isSome && result.any fun os => decide (scan t.balance os (some ys) = some [])

def verify (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) (t : Target)
    (ys : List Flow) : Bool :=
  check d plans t (NativeRequest.release table fs d plans s w bs xs a) ys

theorem consume_iff {pending : Option (List Flow)} {es : List LedgerEvent} :
    es.foldl (consume k) pending = some zs ↔ pending = some (project k es ++ zs) := by
  induction es generalizing pending with
  | nil => simp [project]
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    cases h : keep k e
    · simp [consume,h,project]
    cases pending with
    | none => simp [consume,h]
    | some pending =>
      cases pending with
      | nil => simp [consume,h,project]
      | cons x xs =>
        by_cases same : x = delta k e <;> simp [consume,h,project,same]

theorem scan_iff {pending : Option (List Flow)} :
    scan k os pending = some zs ↔ pending = some (project k (events os) ++ zs) := by
  induction os generalizing pending with
  | nil => rfl
  | cons o os ih =>
    rw [show scan k (o :: os) pending = scan k os ((stream o).foldl (consume k) pending)
      from rfl,ih,consume_iff,events_cons,NativeWalletMovements.append,List.append_assoc]

theorem exact_check {result : Option (List Record)} :
    check d plans t result ys = true ↔ view d plans t result = some ys := by
  cases h : select d plans t <;> cases result <;>
    simp [check,view,h,scan_iff,NativeWalletSelection.projected]
  exact eq_comm

theorem correct : verify table fs d plans s w bs xs a t ys = true ↔
    release table fs d plans s w bs xs a t = some ys :=
  exact_check

theorem ordered {other : List (Plan n)} (perm : plans.Perm other) :
    verify table fs d plans s w bs xs a t ys = verify table fs d other s w bs xs a t ys := by
  rw [Bool.eq_iff_iff,correct,correct,NativeWalletStatement.ordered perm]

theorem reject (valid : verify table fs d plans s w bs xs a t ys = true)
    (changed : zs ≠ ys) : verify table fs d plans s w bs xs a t zs = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  exact changed (Option.some.inj ((correct.mp other).symm.trans (correct.mp valid)))

theorem denied (no : release table fs d plans s w bs xs a t = none) :
    verify table fs d plans s w bs xs a t ys = false := by
  simp [Bool.eq_false_iff,correct,no]

end SoraSwap.NativeWalletCheck

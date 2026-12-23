/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageSeries
import SoraSwap.ImageEarliest

/-!
At an arbitrary retained event, match the interval cut against the global
signed operation. The proof uses the journal rank, including earlier
blocks, so equality of two event values cannot identify their positions.
-/
namespace SoraSwap.NativeImagePosition
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps packets review)
open NativePortfolio (Plan select)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeImageIndex (Point Leg Match Bijection Joined Transition)
open NativeSeriesProof (physical)
open PostedLeg (log)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {x : Snapshot} {store : WriterArtifact.Snapshot} {b : Block p n} {out : Record}
  {m : NativeScale.Layout n}

open NativeImageSeries (Ticks Indexed environment)
open MultiSigner (Call)
open SignerTimeline (Event)
variable {ticks : Ticks p n} {left right : List (Block p n)}
  {pre post head tail : List LedgerEvent} {e : LedgerEvent}
  {l r : List (Step p n)} {call : Call n} {first last : List (Ledger.Op n)}
  {op : Ledger.Op n} {t u v : Ledger.State n} {k : Nat} {req : CanonicalRequest.Accepted}

def inspect (plan : ImageCatalog.Plan) (files : List Image)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n) (history : List (Event p)) :
    Ledger.State n → List (Block p n) → Bool
  | _, [] => true
  | s, b :: bs =>
    ImageEarliest.check plan files x store (environment entries table fs ticks s b)
      history s b.steps &&
    inspect plan files entries table fs x store ticks history (ledger s b.steps) bs

theorem inspected {history : List (Event p)}
    (ok : inspect plan files entries table fs x store ticks history s bs = true)
    (cut : bs = left ++ b :: right) :
    ImageEarliest.check plan files x store
      (environment entries table fs ticks (ledger s (steps left)) b)
      history (ledger s (steps left)) b.steps = true := by
  induction left generalizing bs s with
  | nil =>
    subst bs
    exact (Bool.and_eq_true_iff.mp ok).1
  | cons c left ih =>
    subst bs
    rw [show steps (c :: left) = c.steps ++ steps left from rfl,SharedSeries.ledger_append]
    exact ih (Bool.and_eq_true_iff.mp ok).2 rfl

theorem lift (split : bs = left ++ b :: right)
    (prior : ((physical left).filter relevant).length = (log s (steps left)).length)
    (before : pre = physical left ++ head)
    {i : Leg p n} (pair : Match (ledger s (steps left)) b.steps m out i ⟨head,e,tail⟩) :
    steps bs = (steps left ++ i.front) ++ .invoke i.call :: (i.back ++ steps right) ∧
    Ledger.run i.call.inv.auth (ledger s (steps left ++ i.front)) i.call.inv.ops = some i.finish ∧
    (log s (steps left ++ i.front)).length + i.first.length = (pre.filter relevant).length := by
  refine ⟨?_,?_,?_⟩
  · simp [split,steps,pair.paid.1]
  · rw [SharedSeries.ledger_append]
    exact pair.paid.2.1
  · rw [before,List.filter_append,List.length_append,prior,log,SharedSeries.journal_append,
      List.length_append,Nat.add_assoc]
    exact congrArg (fun n => (log s (steps left)).length + n) pair.rank

def Located (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (env : SourceBatch.Inputs n) (s : Ledger.State n) (left : List (Block p n)) (b : Block p n)
    (right : List (Block p n)) (m : NativeScale.Layout n) (os : List Record)
    (l : List (Step p n)) (call : Call n) (r : List (Step p n))
    (first : List (Ledger.Op n)) (op : Ledger.Op n) (last : List (Ledger.Op n))
    (t u v : Ledger.State n) (k : Nat) (req : CanonicalRequest.Accepted) (point : Point) :=
  let opening := ledger s (steps left)
  ∃ front back w o nl nr,
    let i : Leg p n := ⟨front,call,back,t,first,op,last⟩
    l = steps left ++ front ∧ r = back ++ steps right ∧ os[left.length]? = some o ∧
    Match opening b.steps m o i point ∧
    ImageJournal.Receipt plan files reports ports x store env b.steps front call back t k req ∧
    Transition opening b.steps m w b.closing i point u v nl nr

theorem locate (indexed : Indexed plan files reports ports entries table fs x store ticks s bs m os)
    (split : bs = left ++ b :: right) (before : pre = physical left ++ head)
    (event : NativeEffects.trace (NativeDirect.segments b.rows) = head ++ e :: tail)
    (live : relevant e = true)
    (cut : steps bs = l ++ .invoke call :: r) (leg : call.inv.ops = first ++ op :: last)
    (rank : (log s l).length + first.length = (pre.filter relevant).length)
    (delta : OperationDelta.At call.inv.auth (ledger s l) first op last t u v)
    (tag : call.tag = some (k,req)) :
    Located plan files reports ports x store
      (environment entries table fs ticks (ledger s (steps left)) b)
      s left b right m os l call r first op last t u v k req ⟨head,e,tail⟩ := by
  obtain ⟨prior,w,o,record,one⟩ := indexed left b right split
  have hit : Point.live ⟨head,e,tail⟩ o := ⟨by rw [one.shape]; exact event,live⟩
  obtain ⟨i,pair⟩ := one.index.reverse _ hit
  obtain ⟨full,paid,here⟩ := lift split prior before pair
  have ran : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some t := by
    rw [leg]
    exact OperationDelta.run_iff.mpr ⟨u,v,delta⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    PostedIndex.unique full paid pair.paid.2.2 cut ran leg (here.trans rank.symm)
  obtain ⟨key,q,y,z,nl,nr,atCall,receipt,tr⟩ := one.joined _ _ pair
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atCall.symm.trans tag))
  rw [SharedSeries.ledger_append] at delta
  cases Option.some.inj (tr.delta.before.symm.trans delta.before)
  cases Option.some.inj (tr.authorized.symm.trans (OperationDelta.step_iff.mp delta.change))
  exact ⟨i.front,i.back,w,o,nl,nr,rfl,rfl,record,pair,receipt,tr⟩

end SoraSwap.NativeImagePosition

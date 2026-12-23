/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchTape

/-!
For a committed history, take exactly as many private choices as the
request prefix needs. No choice for a later request can influence the
answer. The number required is bounded by the number of calls in the
eighteen routes where the product can matter.
-/
namespace SoraSwap.BranchArchive
open BranchIndex (cost)
open BranchTape (row rows read replay)
open BranchDirect (Ready direct)
open SiteCandidates (Context forget)
open SiteReplay (History)
open SiteJournal (payments)
open SourceBatch (Inputs)
open SourceReplay (requests Rebuilt)
open SourceAudit (Agrees keys)
open SourceStatement (actual project finish)
open PostedHistory (Batch posted)
open RequestBook (Ticket)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open Ledger (Asset State)

variable {n : Nat} {p : Population} {s : State n} {xs l r : List (Step p n)}
  {e : Context n} {ks : List Ticket} {tape : List Nat} {hs : History n}
  {env : Inputs n} {bs : List (Batch n)}

def width (e : Context n) (ks : List Ticket) := cost (rows e ks)

def report (e : Context n) (w : Fin n) (a : Asset) (opening : Nat) (ks : List Ticket)
    (tape : List Nat) :=
  (read e ks tape).bind fun batches => finish opening (project w a batches.flatten)

theorem refused (bad : tape.length ≠ width e ks) :
    read e ks tape = none ∧ (∀ s, replay e s ks tape = none) ∧
      ∀ w a balance, report e w a balance ks tape = none := by
  have failed : read e ks tape = none := by
    cases hit : read e ks tape with
    | some h => exact (bad (BranchTape.size hit).1).elim
    | none => rfl
  simp [failed,replay,report]

theorem split {front back : List Ticket} {first last : History n}
    (ok : read e (front ++ back) tape = some (first ++ last))
    (len : first.length = front.length) :
    read e front (tape.take (width e front)) = some first ∧
    read e back (tape.drop (width e front)) = some last := by
  obtain ⟨once,good⟩ := BranchTape.checked.mp ok
  rw [rows,List.map_append] at good
  obtain ⟨left,right,rfl,count,h,k⟩ := BranchIndex.cut good
    (xs := first) (ys := last) (by simpa using len)
  have size : width e front = left.length := count.symm
  rw [size,List.take_left,List.drop_left]
  exact ⟨BranchTape.checked.mpr ⟨once.sublist (List.sublist_append_left ..),h⟩,
    BranchTape.checked.mpr ⟨once.sublist (List.sublist_append_right ..),k⟩⟩

theorem bound (ready : Ready env.model.entries env.model.table env.model.functions)
    (good : ∀ b ∈ bs, Agrees env b ∧ b.ops ≠ []) :
    width (forget env) (keys bs) ≤ (bs.filter fun b => !direct b.name).length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have tail := ih (fun x h => good x (List.mem_cons_of_mem _ h))
    obtain ⟨⟨k,q,tag,pred,priced⟩,active⟩ := good b List.mem_cons_self
    obtain ⟨t,restored,rest⟩ := Option.bind_eq_some_iff.mp priced
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp rest
    have name : t.signature.root = b.name := congrArg Batch.name (Option.some.inj hit)
    have eq : keys (b :: bs) = (k,q) :: keys bs := by simp [keys,tag]
    rw [eq]
    cases mode : direct b.name with
    | true =>
      have one := BranchTape.direct_row (key := (k,q)) ready pred active restored (name ▸ mode)
      simpa [width,cost,rows,mode,one] using tail
    | false =>
      simp only [width,cost,rows,List.map_cons,List.filter_cons,mode] at tail ⊢
      split <;> simp <;> omega

def Recorded (env : Inputs n) (s : State n) (xs : List (Step p n)) (tape : List Nat) :=
  read (forget env) (requests s xs) tape = some (payments s xs)

theorem prefixRead (ok : Recorded env s xs tape) (before : Rebuilt env s l) (cut : xs = l ++ r) :
    Recorded env s l (tape.take (width (forget env) (requests s l))) ∧
    Recorded env (ledger s l) r (tape.drop (width (forget env) (requests s l))) := by
  obtain ⟨first,hit⟩ := BranchTape.exists_code before
  have len := (BranchTape.size (BranchTape.replay_iff.mp hit).1).2
  unfold Recorded at ok
  rw [cut,requests,payments,PostedHistory.append,keys,List.filterMap_append,List.map_append] at ok
  exact split ok len

structure Result (env : Inputs n) (s : State n) (l : List (Step p n)) (code : List Nat) : Prop where
  exact : replay (forget env) s (requests s l) code = some (payments s l,ledger s l)
  length : code.length = width (forget env) (requests s l)
  bound : code.length ≤ ((posted s l).filter fun b => !direct b.name).length
  unique : ∀ other, Recorded env s l other → code = other
  wallet : ∀ w a, report (forget env) w a (s.balance a w) (requests s l) code =
    some ⟨actual s l w a,(ledger s l).balance a w⟩

theorem result (ready : Ready env.model.entries env.model.table env.model.functions)
    (cert : SourceCertificate.Result env s xs) (hit : Recorded env s xs tape) :
    Result env s xs tape := by
  have len := (BranchTape.size hit).1
  have valid : ∀ b ∈ posted s xs, Agrees env b ∧ b.ops ≠ [] := by
    intro b mem
    obtain ⟨_,_,_,_,_,rfl,_,nonempty⟩ := EdHistory.occurrence mem
    exact ⟨cert.perBatch _ mem,nonempty⟩
  refine ⟨BranchTape.replay_iff.mpr ⟨hit,(SiteJournal.member cert.exact).2⟩,len,
    len.symm ▸ bound ready valid,fun _ next => BranchTape.canonical hit next,?_⟩
  intro w a
  have gross : project w a (payments s xs).flatten = actual s xs w a := by
    rw [SiteJournal.journal]
    simp [actual,project,Accounting.sumFor,AssetHistory.total,Function.comp_def]
  unfold Recorded at hit
  rw [report,hit,Option.bind_some,gross,finish,← SourceStatement.equation]
  simp

end SoraSwap.BranchArchive

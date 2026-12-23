/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmHolding
import SoraSwap.DlmmVerify
import SoraSwap.DlmmSeries
import SoraSwap.CodeC10IntervalOutput

/-! One state commitment per boundary, one optional pair of point
openings per batch. Require both openings for every liquidity edit. -/
namespace SoraSwap.CodeC10DlmmWitness
open CodeC10DlmmHolding (Trust Linked Pair)
open StateCell (Codec)
open StatePoint (Store commitment)
open StateRoot (Word Bytes)
open LiquidityPosted (Manager State Ready)
open DlmmVerify (Observation one scan)
open DlmmReturn (Notice)
open DlmmPayment (Paid)
open PostedHistory (Batch batch)
open MultiSigner (Call)
open CodeC10IntervalOutput (Hidden hidden)

abbrev Frame := Store × Option Pair
abbrev Evidence := Word × Option Pair

def project (f : Frame) : Evidence := (commitment f.1,f.2)

def trusted (w : Store) : List Frame → Prop
  | [] => True
  | f :: fs => Trust w f.1 f.2 ∧ trusted f.1 fs

def replay {n : Nat} (c : Manager n) (s : State n) (root : Word) :
    List Evidence → List Codec → List (Observation n) → Bool
  | [],[],[] => true
  | e :: es,k :: ks,o :: os =>
    (one c s o).any fun (t,r) =>
      CodeC10DlmmHolding.check k o.policy c s t r root e.1 e.2 &&
        replay c t e.1 es ks os
  | _,_,_ => false

variable {n : Nat} {c : Manager n} {s t z : State n} {w : Store} {fs : List Frame}
  {bs : List (Batch n)} {ks : List Codec} {os : List (Observation n)}
  {rs : List (Notice n)} {r : Notice n} {i : Nat}

inductive History (c : Manager n) :
    State n → Store → List Frame → List Codec → List (Observation n) →
    List (Notice n) → State n → Prop where
  | nil {s : State n} {w : Store} (ready : Ready c s) : History c s w [] [] [] [] s
  | cons {s t z : State n} {w : Store} {f : Frame} {fs : List Frame} {k : Codec}
      {ks : List Codec} {o : Observation n} {os : List (Observation n)}
      {r : Notice n} {rs : List (Notice n)} {x : Call n}
      (head : one c s o = some (t,r))
      (origin : o.posted = batch x)
      (paid : Paid o.policy c s t x r)
      (tied : Linked k o.policy c s t x r w f.1 f.2)
      (tail : History c t f.1 fs ks os rs z) :
      History c s w (f :: fs) (k :: ks) (o :: os) (r :: rs) z

theorem origins (run : DlmmSeries.Chain c s bs rs z) :
    ∀ b ∈ bs, ∃ x, b = batch x := by
  induction run with
  | nil => simp
  | cons _ _ _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨_,rfl⟩
    · exact ih b more

theorem history (ready : Ready c s) (trust : trusted w fs)
    (origin : ∀ b ∈ os.map Observation.posted, ∃ x, b = batch x)
    (seen : scan c s os = some (z,rs))
    (ok : replay c s (commitment w) (fs.map project) ks os = true) :
    History c s w fs ks os rs z := by
  induction fs generalizing s w ks os rs with
  | nil =>
    cases ks <;> cases os <;> simp [replay] at ok
    simp only [scan,Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact .nil ready
  | cons f fs ih =>
    cases ks with
    | nil => cases os <;> contradiction
    | cons k ks =>
      cases os with
      | nil => contradiction
      | cons o os =>
        obtain ⟨u,r,rs,first,more,rfl⟩ := DlmmVerify.cons.mp seen
        obtain ⟨x,posted⟩ := origin o.posted (by simp)
        have pay := (DlmmVerify.accepted ready posted first).1
        simp only [List.map_cons,replay,first,Option.any_some,Bool.and_eq_true,project] at ok
        exact .cons first posted pay (CodeC10DlmmHolding.linked pay trust.1 ok.1)
          (ih pay.after trust.2 (fun b mem => origin b (List.mem_cons_of_mem _ mem)) more ok.2)

theorem shape (run : History c s w fs ks os rs z) :
    fs.length = rs.length ∧ ks.length = rs.length ∧ os.length = rs.length := by
  induction run with
  | nil => simp
  | cons _ _ _ _ _ ih => simp [ih.1,ih.2.1,ih.2.2]

theorem indexed (run : History c s w fs ks os rs z) (hit : rs[i]? = some r) :
    ∃ a b db f k o x, (w :: fs.map Prod.fst)[i]? = some db ∧ fs[i]? = some f ∧
      ks[i]? = some k ∧ os[i]? = some o ∧ o.posted = batch x ∧
      one c a o = some (b,r) ∧ Paid o.policy c a b x r ∧
      Linked k o.policy c a b x r db f.1 f.2 := by
  induction run generalizing i with
  | nil => simp at hit
  | cons first orig paid link _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,orig,first,paid,link⟩
    | succ i =>
      obtain ⟨a,b,db,f,k,o,x,prev,frame,codec,obs,post,step,settled,tied⟩ := ih hit
      exact ⟨a,b,db,f,k,o,x,prev,frame,codec,obs,post,step,settled,tied⟩

def privateBytes (p : StatePoint.Proof) :=
  p.path :: p.answer.result.toList

def needles (e : Evidence) : List Bytes :=
  match e.2 with
  | none => []
  | some pair => privateBytes pair.prior ++ privateBytes pair.after

def screen (es : List Evidence) (out : Bytes) :=
  CodeC10Intervals.starts (CodeC10ArgumentOutput.clear (es.flatMap needles)) out

theorem protectedBytes {es : List Evidence} {e : Evidence} {out : Bytes} {p : Pair}
    (ok : screen es out = true) (hit : e ∈ es) (present : e.2 = some p) :
    Hidden (privateBytes p.prior) out ∧ Hidden (privateBytes p.after) out := by
  have absent := hidden.mp ok
  constructor
  · apply CodeC10IntervalOutput.subset absent
    intro b mem
    exact List.mem_flatMap.mpr ⟨e,hit,by rw [needles,present]; exact List.mem_append_left _ mem⟩
  · apply CodeC10IntervalOutput.subset absent
    intro b mem
    exact List.mem_flatMap.mpr ⟨e,hit,by rw [needles,present]; exact List.mem_append_right _ mem⟩

end SoraSwap.CodeC10DlmmWitness

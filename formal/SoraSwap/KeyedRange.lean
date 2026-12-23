/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedPoint
import SoraSwap.KeyedInterval

/-! Verify a contiguous slice of a certified table. The two rank hints
are checked against actual lookups or the unique empty commitment.
Boundary values need not be disclosed. -/
namespace SoraSwap.KeyedRange
open KeyedWorld (Position Row World Frame Bound frames root rows commitment empty Ordered)
open KeyedRank (Proof Path rank)
open KeyedPoint (Trust)
open KeyedInterval (Span Bracket Consecutive Exact)
open StateRoot (Bytes Word)

structure Boundary where
  position : Position
  proof : Proof

structure Item where
  row : Row
  proof : Proof

structure Range where
  start : Nat
  count : Nat
  left : Option Boundary
  items : List Item
  right : Option Boundary

def Range.data (r : Range) := r.items.map Item.row
def Range.stop (r : Range) := r.start + r.data.length

def edge (schema expected : Word) (b : Boundary) (atRow count : Nat) :=
  ((rank schema expected b.position b.proof).any fun u =>
    decide (u.rank = atRow ∧ u.top.count = count)) &&
  b.proof.terminal.any (fun x => decide (x.key = b.position.hash))

def prior (schema expected : Word) (s : Span) (r : Range) :=
  match r.left with
  | none => decide (r.start = 0)
  | some b => decide (0 < r.start ∧ b.position.before s.first) &&
    edge schema expected b (r.start-1) r.count

def next (schema expected : Word) (s : Span) (r : Range) :=
  match r.right with
  | none => decide (r.stop = r.count)
  | some b => decide (s.stop b.position) && edge schema expected b r.stop r.count

def body (schema expected : Word) (s : Span) (count : Nat) : Nat → List Item → Bool
  | _,[] => true
  | i,x :: xs =>
    decide (s.inside x.row.pos ∧ x.proof.terminal = some x.row.opening) &&
      ((rank schema expected x.row.pos x.proof).any fun u =>
        decide (u.rank = i ∧ u.top.count = count)) &&
      body schema expected s count (i+1) xs

def verify (schema expected : Word) (s : Span) (r : Range) :=
  s.first.valid && s.upper.all (fun x => decide (s.lower < x)) && decide (r.items.length ≤ 8192) &&
  prior schema expected s r && body schema expected s r.count r.start r.items &&
  next schema expected s r &&
  (r.count != 0 || decide (commitment schema empty = expected))

def Trusted (schema : Word) (db : World) (r : Range) :=
  (∀ b ∈ r.left, Trust schema db b.position none b.proof) ∧
  (∀ x ∈ r.items, Trust schema db x.row.pos (some x.row.data) x.proof) ∧
  (∀ b ∈ r.right, Trust schema db b.position none b.proof) ∧
  (r.count = 0 → Bound [.root schema empty] (frames schema db))

variable {schema : Word} {db : World} {s : Span} {r : Range} {b : Boundary}
  {i n : Nat} {xs : List Item}

theorem anySome {α : Type} {a : Option α} {f : α → Bool}
    (ok : a.any f = true) : ∃ x, a = some x ∧ f x = true := by
  cases a with
  | none => contradiction
  | some x => exact ⟨x,rfl,ok⟩

theorem neighbor (safe : Trust schema db b.position none b.proof)
    (pass : edge schema (root schema db) b i n = true) :
    n = (rows db).length ∧ ∃ x, (rows db)[i]? = some x ∧ x.pos = b.position := by
  obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨u,ran,both⟩ := anySome a
  obtain ⟨x,hit,key⟩ := anySome t
  obtain ⟨eq,tot⟩ := of_decide_eq_true both
  obtain ⟨row,atRow,atKey,_⟩ := KeyedPoint.boundary ran hit (of_decide_eq_true key) safe
  exact ⟨tot.symm.trans (KeyedRank.authenticated ran safe.1).1,row,eq ▸ atRow,atKey⟩

theorem sequence (safe : ∀ x ∈ xs, Trust schema db x.row.pos (some x.row.data) x.proof)
    (ok : body schema (root schema db) s n i xs = true) :
    Consecutive (rows db) (xs.map Item.row) i ∧
    (∀ x ∈ xs.map Item.row, s.inside x.pos) ∧
    (xs ≠ [] → n = (rows db).length) := by
  induction xs generalizing i with
  | nil => simp [Consecutive]
  | cons y ys ih =>
    simp only [body,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨inside,hit⟩,proof⟩,more⟩ := ok
    obtain ⟨u,ran,both⟩ := anySome proof
    obtain ⟨eq,tot⟩ := of_decide_eq_true both
    have one := safe y List.mem_cons_self
    have present := KeyedPoint.present ran hit one
    obtain ⟨seq,rest,_⟩ := ih (fun x mem => safe x (List.mem_cons_of_mem _ mem)) more
    refine ⟨?_,?_,fun _ => tot.symm.trans (KeyedRank.authenticated ran one.1).1⟩
    · intro j x atJ
      cases j with
      | zero =>
        cases Option.some.inj atJ
        rw [Nat.add_zero,← eq]
        exact present
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact seq _ _ atJ
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact inside
      · exact rest _ later

theorem complete (order : Ordered db) (safe : Trusted schema db r)
    (ok : verify schema (root schema db) s r = true) :
    r.count = (rows db).length ∧ Exact s (rows db) r.data := by
  simp only [verify,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,before⟩,inside⟩,after⟩,zero⟩ := ok
  obtain ⟨seq,part,total⟩ := sequence safe.2.1 inside
  have left : (r.start = 0 ∨ ∃ i x, r.start = i+1 ∧
      (rows db)[i]? = some x ∧ x.pos.before s.first) ∧
      (r.start ≠ 0 → r.count = (rows db).length) := by
    unfold prior at before
    split at before
    · have start := of_decide_eq_true before
      exact ⟨.inl start,fun ne => False.elim (ne start)⟩
    · rename_i priorB hb
      obtain ⟨lt,atKey⟩ := Bool.and_eq_true_iff.mp before
      obtain ⟨pos,earlier⟩ := of_decide_eq_true lt
      obtain ⟨size,x,hit,same⟩ := neighbor (safe.1 _ hb) atKey
      exact ⟨.inr ⟨_,x,by omega,hit,by rw [same]; exact earlier⟩,fun _ => size⟩
  have finish : r.count = (rows db).length ∧
      (r.stop = (rows db).length ∨ ∃ x, (rows db)[r.stop]? = some x ∧ s.stop x.pos) := by
    unfold next at after
    split at after
    · have endAt := of_decide_eq_true after
      have len : r.count = (rows db).length := by
        by_cases start : r.start = 0
        · by_cases noneAt : r.items = []
          · have z : r.count = 0 := by simpa [Range.stop,Range.data,noneAt,start] using endAt.symm
            simp [z] at zero
            have eq : Frame.root schema empty = Frame.root schema (KeyedWorld.top db) :=
              safe.2.2.2 z _ List.mem_cons_self _ List.mem_cons_self zero
            rw [z,← KeyedWorld.cardinality,← (Frame.root.inj eq).2]
            rfl
          · exact total noneAt
        · exact left.2 start
      exact ⟨len,.inl (endAt.trans len)⟩
    · rename_i afterB hb
      obtain ⟨endAt,atKey⟩ := Bool.and_eq_true_iff.mp after
      obtain ⟨size,x,hit,same⟩ := neighbor (safe.2.2.1 _ hb) atKey
      exact ⟨size,.inr ⟨x,hit,by rw [same]; exact of_decide_eq_true endAt⟩⟩
  exact ⟨finish.1,KeyedInterval.complete order ⟨left.1,finish.2⟩ seq part⟩

end SoraSwap.KeyedRange

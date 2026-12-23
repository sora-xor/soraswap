/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchScope

/-!
A private receipt needs no selector at a position where just one
nonempty payment is feasible. Otherwise store the zero-based rank of
the actual payment. Candidate order is fixed by the reviewed tables.
Each row has to be distinct. Empty rows, invalid ranks and leftover
selectors fail closed. No assertion here authenticates a selector.
-/
namespace SoraSwap.BranchIndex

variable {α β : Type}

def rank [DecidableEq β] (see : α → β) (value : β) : List α → Option Nat
  | [] => none
  | x :: more => if see x = value then some 0 else (rank see value more).map Nat.succ

theorem index [DecidableEq β] {see : α → β} (faithful : ∀ x y, see x = see y ↔ x = y)
    {row : List α} (distinct : row.Nodup) (value : β) (i : Nat) :
    rank see value row = some i ↔ ∃ x, row[i]? = some x ∧ see x = value := by
  induction row generalizing i with
  | nil => simp [rank]
  | cons x more ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    cases i with
    | zero => simp [rank,Option.map_eq_some_iff]
    | succ i =>
      by_cases eq : see x = value
      · simp only [rank,eq,↓reduceIte,List.getElem?_cons_succ,Option.some.injEq,
          Nat.zero_ne_add_one,false_iff,not_exists,not_and]
        intro y hit same
        have := (faithful y x).mp (same.trans eq.symm)
        subst y
        exact fresh (List.mem_of_getElem? hit)
      simp [rank,eq,Option.map_eq_some_iff,ih rest]

def prepend (row : List α) (i : Nat) (tail : List Nat) :=
  if row.length = 1 then tail else i :: tail

def select (row : List α) (tape : List Nat) : Option (α × List Nat) :=
  if row.length = 1 then row[0]?.map (·,tape) else
  match tape with
  | [] => none
  | i :: rest => row[i]?.map (·,rest)

theorem select_iff {row : List α} {tape tail : List Nat} {x : α} :
    select row tape = some (x,tail) ↔
      ∃ i, row[i]? = some x ∧ tape = prepend row i tail := by
  by_cases one : row.length = 1
  · simp only [select,prepend,one,↓reduceIte,Option.map_eq_some_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨v,hit,rfl,rfl⟩
      exact ⟨0,hit,rfl⟩
    rintro ⟨i,hit,rfl⟩
    have bound := (List.getElem?_eq_some_iff.mp hit).choose
    rw [show i = 0 by omega] at hit
    exact ⟨_,hit,rfl,rfl⟩
  cases tape <;> simp [select,prepend,one,Option.map_eq_some_iff] <;> grind

def encode [DecidableEq β] (see : α → β) : List (List α) → List β → Option (List Nat)
  | [],[] => some []
  | row :: rows,y :: ys => do
    let i ← rank see y row
    let rest ← encode see rows ys
    return prepend row i rest
  | _,_ => none

def decode : List (List α) → List Nat → Option (List α)
  | [],tape => if tape = [] then some [] else none
  | row :: rows,tape => do
    let (x,rest) ← select row tape
    let xs ← decode rows rest
    return x :: xs

def Rows (rows : List (List α)) := ∀ row ∈ rows, row.Nodup

def Fits : List (List α) → List α → Prop
  | [],[] => True
  | row :: rows,x :: xs => x ∈ row ∧ Fits rows xs
  | _,_ => False

variable {rows : List (List α)} {tape : List Nat} {xs : List α}

theorem cons {row : List α} {x : α} :
    decode (row :: rows) tape = some (x :: xs) ↔
      ∃ i rest, row[i]? = some x ∧ decode rows rest = some xs ∧ tape = prepend row i rest := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,select_iff,
    Option.pure_def,Option.some.injEq,List.cons.injEq]
  grind

theorem exact [DecidableEq β] {see : α → β} (faithful : ∀ x y, see x = see y ↔ x = y)
    (distinct : Rows rows) (ys : List β) :
    encode see rows ys = some tape ↔ ∃ xs, decode rows tape = some xs ∧ xs.map see = ys := by
  induction rows generalizing tape ys with
  | nil => cases ys <;> cases tape <;> simp [encode,decode]
  | cons row rows ih =>
    have current := distinct _ List.mem_cons_self
    have later : Rows rows := fun r h => distinct _ (List.mem_cons_of_mem _ h)
    cases ys with
    | nil => simp [encode,decode,Option.bind_eq_some_iff]
    | cons y ys =>
      simp only [encode,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        index faithful current,ih later]
      constructor
      · rintro ⟨i,⟨x,atI,rfl⟩,more,⟨zs,tail,rfl⟩,rfl⟩
        exact ⟨x::zs,cons.mpr ⟨i,more,atI,tail,rfl⟩,rfl⟩
      rintro ⟨_ | ⟨x,zs⟩,hit,e⟩
      · contradiction
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨i,more,atI,tail,rfl⟩ := cons.mp hit
      exact ⟨i,⟨x,atI,rfl⟩,more,⟨zs,tail,rfl⟩,rfl⟩

theorem possible : (∃ tape, decode rows tape = some xs) ↔ Fits rows xs := by
  induction rows generalizing xs with
  | nil =>
    cases xs <;> simp [decode,Fits] <;> grind
  | cons row rows ih =>
    cases xs with
    | nil => simp [decode,Fits,Option.bind_eq_some_iff]
    | cons x xs =>
      simp only [cons,Fits,← ih,List.mem_iff_getElem?]
      grind

def cost (rows : List (List α)) := (rows.filter fun r => r.length != 1).length

theorem size (ok : decode rows tape = some xs) :
    tape.length = cost rows ∧ xs.length = rows.length := by
  induction rows generalizing tape xs with
  | nil => cases tape <;> simp [decode,cost] at ok ⊢; simp [← ok]
  | cons row rows ih =>
    cases xs with
    | nil => simp [decode,Option.bind_eq_some_iff] at ok
    | cons x xs =>
      obtain ⟨i,more,_,hit,rfl⟩ := cons.mp ok
      obtain ⟨count,len⟩ := ih hit
      by_cases one : row.length = 1 <;> simp [cost,prepend,one,count,len]

theorem inverse [DecidableEq β] {see : α → β} (faithful : ∀ x y, see x = see y ↔ x = y)
    (distinct : Rows rows) :
    encode see rows (xs.map see) = some tape ↔ decode rows tape = some xs := by
  rw [exact faithful distinct]
  have inj (ys zs : List α) (eq : ys.map see = zs.map see) : ys = zs := by
    induction ys generalizing zs with
    | nil => simpa using eq.symm
    | cons y ys ih =>
      cases zs with
      | nil => contradiction
      | cons z zs =>
        obtain ⟨h,t⟩ := List.cons.inj eq
        rw [(faithful ..).mp h,ih _ t]
  exact ⟨fun ⟨ys,hit,eq⟩ => (inj ys xs eq) ▸ hit,fun h => ⟨_,h,rfl⟩⟩

theorem canonical [DecidableEq α] (distinct : Rows rows)
    {other : List Nat} (one : decode rows tape = some xs) (two : decode rows other = some xs) :
    tape = other := by
  have encodeIff (t : List Nat) := inverse (see := id) (xs := xs) (tape := t)
    (fun _ _ => Iff.rfl) distinct
  exact Option.some.inj (((encodeIff _).mpr one).symm.trans ((encodeIff _).mpr two))

theorem cut {front back : List (List α)} {ys : List α}
    (ok : decode (front ++ back) tape = some (xs ++ ys))
    (len : xs.length = front.length) :
    ∃ first second, tape = first ++ second ∧ first.length = cost front ∧
      decode front first = some xs ∧ decode back second = some ys := by
  induction front generalizing tape xs with
  | nil =>
    simp at len
    subst xs
    exact ⟨[],tape,rfl,rfl,rfl,ok⟩
  | cons row front ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨i,rest,hit,next,rfl⟩ := cons.mp ok
      obtain ⟨first,second,rfl,_,left,right⟩ := ih next (by simpa using len)
      have prev : decode (row :: front) (prepend row i first) = some (x :: xs) := cons.mpr ⟨i,first,hit,left,rfl⟩
      exact ⟨_,second,by unfold prepend; split <;> rfl,(size prev).1,prev,right⟩

theorem only {row : List α} {x : α} (hit : x ∈ row) :
    (∀ y ∈ row, y = x) → row.Nodup → row = [x] := by
  intro same unique
  cases row with
  | nil => contradiction
  | cons u us =>
    have head := same u List.mem_cons_self
    subst u
    have no := (List.nodup_cons.mp unique).1
    cases us with
    | nil => rfl
    | cons y more =>
      exact (no (by rw [← same y (by simp)]; simp)).elim

end SoraSwap.BranchIndex

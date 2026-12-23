/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PaymentPartition
import SoraSwap.PaymentCuts

/-! Use a rank only where several next payments are still compatible
with the entire remaining event stream. Ranks are conditional on the
already chosen prefix and can disclose private request boundaries. -/
namespace SoraSwap.PaymentRanks
open PaymentPartition (Match possible possible_iff recover unique_iff)
open BranchIndex (Fits Rows select prepend rank cost)

variable {α β : Type} [DecidableEq α] [DecidableEq β] {render : α → List β}
    {row : List α} {rows : List (List α)} {x : α} {xs ys : List α}
    {flat : List β} {groups : List (List β)} {code : List Nat}

def choices (render : α → List β) (row : List α) (rows : List (List α)) (flat : List β) :=
  row.filter fun x =>
    decide (render x <+: flat) && possible render rows (flat.drop (render x).length)

theorem candidate : x ∈ choices render row rows flat ↔
    ∃ xs, Match render (row :: rows) flat (x :: xs) := by
  simp only [choices,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,possible_iff,
    Match,Fits,List.flatMap_cons]
  constructor
  · rintro ⟨mem,⟨tail,rfl⟩,more,ok,hit⟩
    rw [List.drop_left] at hit
    exact ⟨more,⟨mem,ok⟩,by rw [hit]⟩
  · rintro ⟨ys,⟨mem,ok⟩,rfl⟩
    exact ⟨mem,⟨_,rfl⟩,ys,ok,by rw [List.drop_left]⟩

theorem distinct (nd : row.Nodup) : (choices render row rows flat).Nodup :=
  nd.sublist List.filter_sublist

def read (render : α → List β) : List (List α) → List β → List Nat → Option (List α)
  | [],flat,code => if flat = [] ∧ code = [] then some [] else none
  | row :: rows,flat,code => do
    let (x,rest) ← select (choices render row rows flat) code
    let xs ← read render rows (flat.drop (render x).length) rest
    return x :: xs

def pack (render : α → List β) :
    List (List α) → List β → List (List β) → Option (List Nat)
  | [],flat,[] => if flat = [] then some [] else none
  | row :: rows,flat,b :: bs => do
    let active := choices render row rows flat
    let i ← rank render b active
    let tail ← pack render rows (flat.drop b.length) bs
    return prepend active i tail
  | _,_,_ => none

theorem step :
    read render (row :: rows) flat code = some (x :: xs) ↔
      ∃ i rest, (choices render row rows flat)[i]? = some x ∧
        read render rows (flat.drop (render x).length) rest = some xs ∧
        code = prepend (choices render row rows flat) i rest := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    BranchIndex.select_iff,Option.pure_def,Option.some.injEq,List.cons.injEq]
  grind

theorem fits : (∃ code, read render rows flat code = some xs) ↔ Match render rows flat xs := by
  induction rows generalizing flat xs with
  | nil => cases xs <;> simp [read,Match,Fits] <;> grind
  | cons row rows ih =>
    cases xs with
    | nil => simp [read,Match,Fits,Option.bind_eq_some_iff]
    | cons x xs =>
      constructor
      · rintro ⟨code,pass⟩
        obtain ⟨i,rest,first,sent,_⟩ := step.mp pass
        obtain ⟨mem,sub,_⟩ := List.mem_filter.mp (List.mem_of_getElem? first)
          |>.imp_right (fun h => Bool.and_eq_true_iff.mp h)
        have tail := ih.mp ⟨rest,sent⟩
        exact ⟨⟨mem,tail.1⟩,PaymentCuts.strip.mp ⟨sub,tail.2.symm⟩⟩
      · intro ok
        obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (candidate.mpr ⟨xs,ok⟩)
        have sub : render x ++ xs.flatMap render = flat := ok.2
        obtain ⟨rest,seen⟩ := (ih (flat := flat.drop (render x).length) (xs := xs)).mpr
          ⟨(show x ∈ row ∧ Fits rows xs from ok.1).2,(PaymentCuts.strip.mpr sub).2.symm⟩
        exact ⟨_,step.mpr ⟨i,rest,hit,seen,rfl⟩⟩

theorem packed (faithful : ∀ x y, render x = render y ↔ x = y) (distinctRows : Rows rows) :
    pack render rows flat groups = some code ↔
      ∃ xs, read render rows flat code = some xs ∧ xs.map render = groups := by
  induction rows generalizing flat groups code with
  | nil =>
    cases groups <;> simp [pack,read] <;> grind
  | cons row rows ih =>
    have nd : row.Nodup := distinctRows _ List.mem_cons_self
    have tail : Rows rows := fun r mem => distinctRows _ (List.mem_cons_of_mem _ mem)
    cases groups with
    | nil => simp [pack,read,Option.bind_eq_some_iff]
    | cons b bs =>
      have idx := BranchIndex.index faithful (distinct (render := render) (rows := rows)
        (flat := flat) nd)
      simp only [pack,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,idx,ih tail]
      constructor
      · rintro ⟨i,⟨x,hit,rfl⟩,rest,⟨xs,pass,rfl⟩,rfl⟩
        exact ⟨_,step.mpr ⟨i,rest,hit,pass,rfl⟩,rfl⟩
      · rintro ⟨_ | ⟨x,xs⟩,pass,eq⟩
        · contradiction
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨i,rest,hit,sent,rfl⟩ := step.mp pass
        exact ⟨i,⟨x,hit,rfl⟩,rest,⟨xs,sent,rfl⟩,rfl⟩

theorem inverse (faithful : ∀ x y, render x = render y ↔ x = y) (nd : Rows rows) :
    pack render rows flat (xs.map render) = some code ↔
      read render rows flat code = some xs := by
  rw [packed faithful nd]
  constructor
  · rintro ⟨ys,ok,mapped⟩
    have eq := (List.map_inj_right (fun u v => (faithful u v).mp)).mp mapped
    exact eq ▸ ok
  · exact fun hit => ⟨_,hit,rfl⟩

theorem bound (ok : read render rows flat code = some xs) :
    code.length ≤ cost rows := by
  induction rows generalizing flat code xs with
  | nil =>
    simp only [read] at ok
    split at ok
    · rename_i h; rw [h.2]; exact Nat.zero_le _
    · contradiction
  | cons row rows ih =>
    cases xs with
    | nil => simp [read,Option.bind_eq_some_iff] at ok
    | cons x xs =>
      obtain ⟨i,rest,hit,tail,rfl⟩ := step.mp ok
      have le := ih tail
      have sub : (choices render row rows flat).length ≤ row.length :=
        List.length_filter_le _ _
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      by_cases one : row.length = 1
      · have exactOne : (choices render row rows flat).length = 1 := by omega
        simpa [cost,one,prepend,exactOne] using le
      · have more : cost (row :: rows) = cost rows + 1 := by simp [cost,one]
        rw [more,prepend]
        split <;> simp <;> omega

theorem forced (nd : Rows rows) : read render rows flat [] = some xs ↔
    Match render rows flat xs ∧ ∀ ys, Match render rows flat ys → ys = xs := by
  induction rows generalizing flat xs with
  | nil =>
    cases xs
    · have none : ∀ ys : List α, Fits [] ys → ys = [] := by rintro (_ | ⟨_,_⟩) h <;> first | rfl | contradiction
      simp [read,Match,Fits]
      grind
    · simp [read,Match,Fits]
  | cons row rows ih =>
    have head := distinct (render := render) (rows := rows) (flat := flat)
      (nd row List.mem_cons_self)
    have rest : Rows rows := fun r h => nd _ (List.mem_cons_of_mem _ h)
    cases xs with
    | nil => simp [read,Match,Fits,Option.bind_eq_some_iff]
    | cons x xs =>
      constructor
      · intro ok
        refine ⟨fits.mp ⟨_,ok⟩,?_⟩
        obtain ⟨i,code,entry,tail,eq⟩ := step.mp ok
        unfold prepend at eq
        split at eq
        · rename_i one
          subst code
          rintro (_ | ⟨y,ys⟩) other
          · exact False.elim other.1
          obtain ⟨j,also⟩ := List.mem_iff_getElem?.mp (candidate.mpr ⟨ys,other⟩)
          have ilt := (List.getElem?_eq_some_iff.mp entry).choose
          have jlt := (List.getElem?_eq_some_iff.mp also).choose
          rw [show j = i by omega] at also
          cases Option.some.inj (entry.symm.trans also)
          have sub : render x ++ ys.flatMap render = flat := other.2
          exact congrArg (List.cons x) (((ih rest).mp tail).2 ys
            ⟨(show x ∈ row ∧ Fits rows ys from other.1).2,(PaymentCuts.strip.mpr sub).2.symm⟩)
        · contradiction
      · rintro ⟨hit,all⟩
        have chosen := candidate.mpr ⟨xs,hit⟩
        have shape := BranchIndex.only chosen (fun y mem => by
          obtain ⟨ys,ok⟩ := candidate.mp mem
          exact (List.cons.inj (all _ ok)).1) head
        have sub : render x ++ xs.flatMap render = flat := hit.2
        have tail : Match render rows (flat.drop (render x).length) xs :=
          ⟨(show x ∈ row ∧ Fits rows xs from hit.1).2,(PaymentCuts.strip.mpr sub).2.symm⟩
        refine step.mpr ⟨0,[],by rw [shape]; rfl,(ih rest).mpr ⟨tail,?_⟩,by rw [shape]; rfl⟩
        intro ys possible
        refine (List.cons.inj (all (x :: ys) ⟨⟨(show x ∈ row ∧ Fits rows xs from hit.1).1,
          possible.1⟩,?_⟩)).2
        exact PaymentCuts.strip.mp ⟨(PaymentCuts.strip.mpr sub).1,possible.2.symm⟩

theorem empty (nd : Rows rows) : read render rows flat [] = recover render rows flat := by
  apply Option.ext
  intro xs
  exact (forced nd).trans unique_iff.symm

end SoraSwap.PaymentRanks

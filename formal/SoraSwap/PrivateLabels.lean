/- SPDX-License-Identifier: Apache-2.0 -/
import Init

/-!
A trusted issuer keeps a private dictionary of values and
returns sequential numbers in order of first use. The transcript reveals
length and the exact equality pattern across requests. The proofs concern
this pure interface. They assume the dictionary stays private and make
no cryptographic or storage security claim.
-/
namespace SoraSwap.PrivateLabels

abbrev Book (α : Type) := List α

variable {α β : Type} [DecidableEq α] [DecidableEq β] {book : Book α} {xs : List α} {x y : α}

/-- Query only enrolled values. An absent value would return the next free number. -/
def code (book : Book α) (x : α) : Nat := book.idxOf x

def put (book : Book α) (x : α) : Book α :=
  if x ∈ book then book else book ++ [x]

def add (book : Book α) (xs : List α) : Book α := xs.foldl put book

theorem add_empty (book : Book α) : add book [] = book :=
  rfl

theorem add_cons (book : Book α) (x : α) (xs : List α) :
    add book (x :: xs) = add (put book x) xs :=
  rfl

theorem add_append (book : Book α) (xs ys : List α) :
    add book (xs ++ ys) = add (add book xs) ys :=
  List.foldl_append

private theorem put_mem : y ∈ put book x ↔ y ∈ book ∨ y = x := by
  unfold put
  split
  · constructor
    · exact Or.inl
    · rintro (h | rfl) <;> assumption
  · simp

theorem member : x ∈ add book xs ↔ x ∈ book ∨ x ∈ xs := by
  induction xs generalizing book with
  | nil => simp [add_empty]
  | cons y ys ih => rw [add_cons,ih,put_mem,List.mem_cons,or_assoc]

theorem extends_book (book : Book α) (xs : List α) : List.IsPrefix book (add book xs) := by
  induction xs generalizing book with
  | nil => exact ⟨[],List.append_nil _⟩
  | cons y ys ih =>
    apply List.IsPrefix.trans _ (ih (put book y))
    unfold put
    split
    · exact ⟨[],List.append_nil _⟩
    · exact ⟨[y],rfl⟩

theorem stable (book xs : List α) {x : α} (mem : x ∈ book) :
    code (add book xs) x = code book x := by
  obtain ⟨tail,eq⟩ := extends_book book xs
  simp only [code,← eq,List.idxOf_append,ite_eq_left mem]

theorem valid (hx : x ∈ book) : code book x < book.length :=
  List.idxOf_lt_length_of_mem hx

theorem read (hx : x ∈ book) : book[code book x]'(valid hx) = x :=
  List.getElem_idxOf (valid hx)

theorem exact_code (hx : x ∈ book) (hy : y ∈ book) :
    code book x = code book y ↔ x = y := by
  constructor
  · intro eq
    calc
      x = book[code book x]'(valid hx) := (read hx).symm
      _ = book[code book y]'(valid hy) := by simp only [eq]
      _ = y := read hy
  · rintro rfl; rfl

theorem nodup (h : book.Nodup) (xs : List α) : (add book xs).Nodup := by
  induction xs generalizing book with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    unfold put
    split
    · exact h
    · simp [List.nodup_append,h]
      grind

theorem fresh (new : x ∉ book) (ys : List α) :
    code (add book (x :: ys)) x = book.length := by
  rw [add_cons,stable _ _ (put_mem.mpr (Or.inr rfl))]
  simp [put,new,code,List.idxOf_append]

theorem rename (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    (book : Book α) (x : α) : code (book.map f) (f x) = code book x := by
  induction book with
  | nil => rfl
  | cons y ys ih =>
    have eq : f y = f x ↔ y = x := ⟨inj _ _,congrArg f⟩
    simp only [code,List.map_cons,List.idxOf_cons,beq_iff_eq,eq] at ih ⊢
    rw [ih]

theorem add_rename (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    (book : Book α) (xs : List α) :
    add (book.map f) (xs.map f) = (add book xs).map f := by
  induction xs generalizing book with
  | nil => rfl
  | cons x xs ih =>
    have mem : f x ∈ book.map f ↔ x ∈ book := by
      constructor
      · intro hit
        obtain ⟨y,h,eq⟩ := List.mem_map.mp hit
        exact inj y x eq ▸ h
      · exact List.mem_map_of_mem
    have one : put (book.map f) (f x) = (put book x).map f := by
      by_cases h : x ∈ book <;> simp [put,mem,h]
    rw [List.map_cons,add_cons,one,ih,add_cons]

/-- The numbers returned for this batch alone. -/
def release (book : Book α) (xs : List α) := xs.map (code (add book xs))

def labels (xs : List α) := release [] xs

theorem length (book : Book α) (xs : List α) : (release book xs).length = xs.length :=
  List.length_map _

theorem release_cons (book : Book α) (x : α) (xs : List α) :
    release book (x :: xs) = code book x :: release (put book x) xs := by
  have head : code (add book (x :: xs)) x = code book x := by
    by_cases mem : x ∈ book
    · exact stable _ _ mem
    · rw [fresh mem]
      exact (List.idxOf_eq_length mem).symm
  rw [release,List.map_cons,head,add_cons]
  rfl

theorem release_append (book : Book α) (xs ys : List α) :
    release book (xs ++ ys) = release book xs ++ release (add book xs) ys := by
  rw [release,List.map_append,add_append]
  exact congrArg (· ++ release (add book xs) ys)
    (List.map_congr_left fun _ h => stable _ _ (member.mpr (Or.inr h)))

theorem release_rename (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    (book : Book α) (xs : List α) :
    release (book.map f) (xs.map f) = release book xs := by
  rw [release,add_rename f inj,List.map_map]
  exact List.map_congr_left (fun _ _ => rename f inj _ _)

theorem labels_rename (f : α → β) (inj : ∀ x y, f x = f y → x = y) (xs : List α) :
    labels (xs.map f) = labels xs :=
  release_rename f inj [] xs

theorem take_release (book : Book α) (xs : List α) (i : Nat) :
    (release book xs).take i = release book (xs.take i) := by
  have fixed : release book xs =
      release book (xs.take i) ++ release (add book (xs.take i)) (xs.drop i) := by
    rw [← release_append,List.take_append_drop]
  rw [fixed]
  by_cases early : i ≤ xs.length
  · have size : (release book (xs.take i)).length = i := by
      rw [length,List.length_take,Nat.min_eq_left early]
    rw [List.take_append_of_le_length (Nat.le_of_eq size.symm)]
    exact (congrArg (fun j => (release book (xs.take i)).take j) size.symm).trans List.take_length
  · rw [← fixed,List.take_of_length_le (by rw [length]; omega),List.take_of_length_le (by omega)]

/-- The visible pattern includes length and every pairwise equality
    at positions in the two lists, even when the value types differ. -/
def Pattern (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧
  ∀ i j, ∀ (_ : i < xs.length) (_ : j < xs.length)
    (_ : i < ys.length) (_ : j < ys.length), xs[i] = xs[j] ↔ ys[i] = ys[j]

private theorem at_label (xs : List α) (i : Nat) (ok : i < xs.length) :
    (labels xs)[i]'(by simpa only [labels,length] using ok) = code (add [] xs) xs[i] :=
  List.getElem_map _

private theorem equal_at (xs : List α) (i j : Nat)
    (a : i < (labels xs).length) (b : j < (labels xs).length) :
    (labels xs)[i] = (labels xs)[j] ↔
      xs[i]'(by simpa only [labels,length] using a) =
      xs[j]'(by simpa only [labels,length] using b) := by
  rw [at_label,at_label]
  exact exact_code (member.mpr (Or.inr (List.getElem_mem _)))
    (member.mpr (Or.inr (List.getElem_mem _)))

theorem pattern_of_labels {ys : List β} (same : labels xs = labels ys) : Pattern xs ys := by
  constructor
  · simpa only [labels,length] using congrArg List.length same
  intro i j hi hj h'i h'j
  have a := equal_at xs i j (by simpa only [labels,length] using hi)
    (by simpa only [labels,length] using hj)
  have b := equal_at ys i j (by simpa only [labels,length] using h'i)
    (by simpa only [labels,length] using h'j)
  simp only [same] at a
  exact a.symm.trans b

/-- A pattern match induces a constructive common renaming. Map each
    observed value to its partner at the first occurrence. The unused
    values remain distinct in the other half of the sum. -/
theorem labels_of_pattern {ys : List β} (same : Pattern xs ys) :
    labels xs = labels ys := by
  have pos (x : α) (h : x ∈ xs) : code xs x < ys.length := same.1 ▸ valid h
  let f : α → α ⊕ β := fun x =>
    if h : x ∈ xs then .inr (ys[code xs x]'(pos _ h)) else .inl x
  have inj : ∀ x y, f x = f y → x = y := by
    intro x y eq
    dsimp only [f] at eq
    split at eq <;> split at eq
    · rename_i hx hy
      have e := (same.2 _ _ (valid hx) (valid hy) (pos _ hx) (pos _ hy)).mpr (Sum.inr.inj eq)
      simpa only [read hx,read hy] using e
    · contradiction
    · contradiction
    · exact Sum.inl.inj eq
  have images : xs.map f = ys.map (Sum.inr (α := α)) := by
    apply List.ext_getElem (by simpa only [List.length_map] using same.1)
    intro i a b
    have hi : i < xs.length := by simpa only [List.length_map] using a
    have hi' : i < ys.length := by simpa only [List.length_map] using b
    have h : xs[i] ∈ xs := List.getElem_mem _
    rw [List.getElem_map,List.getElem_map]
    dsimp only [f]
    rw [dite_eq_left h]
    exact congrArg Sum.inr ((same.2 _ _ (valid h) hi (pos _ h) hi').mp (read h))
  rw [← labels_rename f inj xs,images]
  exact labels_rename _ (fun _ _ => Sum.inr.inj) _

theorem labels_iff {ys : List β} : labels xs = labels ys ↔ Pattern xs ys :=
  ⟨pattern_of_labels,labels_of_pattern⟩

theorem prefix_iff (xs : List α) (ys : List β) (i j : Nat) :
    (labels xs).take i = (labels ys).take j ↔ Pattern (xs.take i) (ys.take j) := by
  rw [labels,labels,take_release,take_release]
  exact labels_iff

theorem number {i : Nat} : i ∈ labels xs ↔ i < (add [] xs).length := by
  constructor
  · intro hit
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hit
    exact valid (member.mpr (Or.inr h))
  · intro lt
    have h : (add [] xs)[i] ∈ xs := by
      simpa only [List.not_mem_nil,false_or] using member.mp (List.getElem_mem lt)
    exact List.mem_map.mpr ⟨_,h,(nodup (by simp) xs).idxOf_getElem i lt⟩

/-- At first use, and only then, the label is exactly the number of
    different earlier values. The suffix has no effect on that label. -/
theorem first (xs : List α) (x : α) (ys : List α) :
    code (add [] (xs ++ x :: ys)) x = (add [] xs).length ↔ x ∉ xs := by
  rw [add_append]
  by_cases used : x ∈ xs
  · have seen : x ∈ add [] xs := member.mpr (Or.inr used)
    rw [stable _ _ seen]
    exact iff_of_false (Nat.ne_of_lt (valid seen)) (fun h => h used)
  · have new : x ∉ add [] xs := by simp [member,used]
    exact iff_of_true (fresh new ys) used

/-- State held by the ideal issuer. The public response is just the
    second component of a query. Access to the state is out of scope. -/
structure Oracle (α : Type) where
  private mk ::
  private values : Book α
  private distinct : values.Nodup

namespace Oracle

def start : Oracle α := ⟨[],by simp⟩

def ask (server : Oracle α) (xs : List α) : Oracle α × List Nat :=
  let next := add server.values xs
  (⟨next,nodup server.distinct xs⟩,xs.map (code next))

theorem ask_append (server : Oracle α) (xs ys : List α) :
    ask server (xs ++ ys) =
      let a := ask server xs
      let b := ask a.1 ys
      (b.1,a.2 ++ b.2) := by
  apply Prod.ext
  · simp [ask,add_append]
  · exact release_append server.values _ _

def run (server : Oracle α) : List (List α) → Oracle α × List Nat
  | [] => (server,[])
  | xs :: rest =>
    let a := ask server xs
    let b := run a.1 rest
    (b.1,a.2 ++ b.2)

theorem run_eq (server : Oracle α) (parts : List (List α)) :
    run server parts = ask server parts.flatten := by
  induction parts generalizing server with
  | nil => rfl
  | cons xs rest ih => rw [run,List.flatten_cons,ask_append,ih]

/-- Concatenated client-visible labels from a fresh issuer. Message
    boundaries, if visible on the transport, would reveal extra lengths. -/
def transcript (parts : List (List α)) : List Nat := (run start parts).2

theorem client (parts : List (List α)) : transcript parts = labels parts.flatten := by
  rw [transcript,run_eq]
  rfl

theorem exact_view (a : List (List α)) (b : List (List β)) :
    transcript a = transcript b ↔ Pattern a.flatten b.flatten := by
  rw [client,client,labels_iff]

theorem exact_prefix (a : List (List α)) (b : List (List β)) (i j : Nat) :
    (transcript a).take i = (transcript b).take j ↔
      Pattern (a.flatten.take i) (b.flatten.take j) := by
  rw [client,client,prefix_iff]

end Oracle

end SoraSwap.PrivateLabels

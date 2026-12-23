/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateReplay

/-! Connect proof paths to the full set of committed entries. In a
    compressed trie each fork separates two nonempty subtrees at the
    indicated bit and stores their common prefix. A missing query may
    diverge inside that prefix. Continuing to a neighboring leaf then
    gives the same answer as stopping immediately. -/
namespace SoraSwap.StateIndex
open StateRoot (Bytes Word key value sharedBits right)
open StateTree (Tree canonical follows)
open StateOpening (route prove answer)
open StatePoint (Store Proof)

def entries : Tree → List (Bytes × Bytes)
  | .entry k v => [(k,v)]
  | .fork _ _ l r => entries l ++ entries r

def side (i : UInt8) (w : Word) (b : Bool) (t : Tree) :=
  ∀ pair ∈ entries t, sharedBits (key pair.1) i = w ∧ right (key pair.1) i = b

def Indexed : Nat → Tree → Prop
  | _,.entry .. => True
  | start,.fork i w l r =>
    start ≤ i.toNat ∧ side i w false l ∧ side i w true r ∧
      Indexed (i.toNat+1) l ∧ Indexed (i.toNat+1) r

/-- The lookup with early exit on prefix mismatch returns a digest. -/
def get (q : Word) : Tree → Option Word
  | .entry k x => if key k = q then some (value x) else none
  | .fork i w l r =>
    if sharedBits q i = w then if right q i then get q r else get q l else none

variable {t : Tree} {first : Nat} {q k v : Bytes} {h : Word}

theorem count (t : Tree) : (entries t).length = t.count := by
  induction t <;> simp_all [entries,Tree.count]

theorem member (t : Tree) (h : Word) : t.terminal h ∈ entries t := by
  induction t with
  | entry => simp [entries,Tree.terminal]
  | fork i w l r left rhs =>
    rw [Tree.terminal,entries,List.mem_append]
    split
    · exact .inr rhs
    · exact .inl left

theorem reaches (ok : Indexed first t) (mem : (k,v) ∈ entries t) :
    t.terminal (key k) = (k,v) := by
  induction t generalizing first with
  | entry => exact (List.mem_singleton.mp mem).symm
  | fork i w l r left rhs =>
    obtain ⟨_,lo,hi,hl,hr⟩ := ok
    rcases List.mem_append.mp mem with one | two
    · have bit : right (key k) i = false := (lo _ one).2
      simp [Tree.terminal,bit,left hl one]
    · have bit : right (key k) i = true := (hi _ two).2
      simp [Tree.terminal,bit,rhs hr two]

theorem exact_entry (ok : Indexed first t) :
    t.read q = some v ↔ (q,v) ∈ entries t := by
  constructor
  · intro hit
    have found := member t (key q)
    unfold Tree.read at hit
    cases eq : t.terminal (key q) with
    | mk a b =>
      simp only [eq] at hit found
      split at hit
      · rename_i same
        cases hit
        exact same ▸ found
      · contradiction
  · intro found
    simp [Tree.read,reaches ok found]

theorem absent (ok : Indexed first t) :
    t.read q = none ↔ ∀ v, (q,v) ∉ entries t := by
  simp only [← exact_entry ok]
  cases t.read q <;> simp

theorem distinct (ok : Indexed first t) :
    ((entries t).map fun p => key p.1).Nodup := by
  induction t generalizing first with
  | entry => simp [entries]
  | fork i w l r left rhs =>
    obtain ⟨_,lo,hi,hl,hr⟩ := ok
    rw [entries,List.map_append,List.nodup_append]
    refine ⟨left hl,rhs hr,?_⟩
    intro x one y two same
    subst y
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp one
    obtain ⟨b,v,eq⟩ := List.mem_map.mp two
    have bit := (hi _ v).2
    rw [eq,(lo _ u).2] at bit
    contradiction

theorem early (ok : Indexed first t) (h : Word) :
    get h t = if key (t.terminal h).1 = h then some (value (t.terminal h).2) else none := by
  induction t generalizing first with
  | entry => rfl
  | fork i w l r left rhs =>
    obtain ⟨_,lo,hi,hl,hr⟩ := ok
    rw [get,Tree.terminal]
    cases bit : right h i
    · have prefixEq := (lo _ (member l h)).1
      by_cases eq : key (l.terminal h).1 = h
      · rw [eq] at prefixEq
        simp [prefixEq,left hl,eq]
      · simp [left hl,eq]
    · have prefixEq := (hi _ (member r h)).1
      by_cases eq : key (r.terminal h).1 = h
      · rw [eq] at prefixEq
        simp [prefixEq,rhs hr,eq]
      · simp [rhs hr,eq]

/-- Neither absence nor a value can be forged by exploiting an early
    exit. A raw-key alias is exposed as a pair of marked hashes. -/
theorem alias_or_equal (ok : Indexed first t) (q : Bytes) :
    get (key q) t = (t.read q).map value ∨
    ∃ k v, (k,v) ∈ entries t ∧ k ≠ q ∧ key k = key q := by
  rw [early ok,Tree.read]
  have mem := member t (key q)
  cases eq : t.terminal (key q) with
  | mk k v =>
    by_cases same : k = q
    · left; simp [same]
    by_cases hit : key k = key q
    · exact .inr ⟨k,v,eq ▸ mem,same,hit⟩
    · left; simp [same,hit]

theorem regular (ok : Indexed first t) (h : Word) :
    canonical (key (t.terminal h).1) first (route h t) = true ∧
      follows h (key (t.terminal h).1) (route h t) = true := by
  induction t generalizing first with
  | entry => exact ⟨rfl,rfl⟩
  | fork i w l r left rhs =>
    obtain ⟨bound,lo,hi,hl,hr⟩ := ok
    cases bit : right h i
    · obtain ⟨share,direction⟩ := lo _ (member l h)
      obtain ⟨yes,go⟩ := left hl
      simp [Tree.terminal,route,bit,canonical,bound,share,direction,yes,follows] at go ⊢
      exact go
    · obtain ⟨share,direction⟩ := hi _ (member r h)
      obtain ⟨yes,go⟩ := rhs hr
      simp [Tree.terminal,route,bit,canonical,bound,share,direction,yes,follows] at go ⊢
      exact go

theorem valid (ok : Indexed 0 t) (q : Bytes) : (prove q (some t)).valid = true := by
  have anchor : (answer q (t.terminal (key q))).anchor q =
      some (key (t.terminal (key q)).1,value (t.terminal (key q)).2) := by
    unfold answer
    split
    · rename_i eq
      simp only [StatePoint.Answer.anchor,eq]
    · rfl
  have shape : t.count = 1 ↔ route (key q) t = [] := by
    cases t with
    | entry => simp [Tree.count,route]
    | fork i w l r =>
      have left := StatePoint.count_positive l
      have rhs := StatePoint.count_positive r
      have big : l.count + r.count ≠ 1 := by omega
      cases bit : right (key q) i <;> simp [route,bit,Tree.count,big]
  obtain ⟨canon,follow⟩ := regular ok (key q)
  have bound := StateTree.canonical_bound _ _ _ canon (by decide)
  simp only [prove,Proof.valid,anchor,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true ⟨StatePoint.count_positive t,shape,by omega⟩,canon⟩,follow⟩

theorem authenticated {p : Proof} (ok : Indexed 0 t) (fits : t.count < 2^64)
    (accepted : StatePoint.verify (StatePoint.commitment (some t)) q p = true)
    (safe : ¬ StateRoot.Conflict p.frames (StatePoint.trace (some t) q)) :
    (∀ v, p.answer.result = some v ↔ (q,v) ∈ entries t) ∧
      (p.answer.result = none ↔ ∀ v, (q,v) ∉ entries t) := by
  have eq := StatePoint.sound (db := some t) fits accepted safe
  change p.answer.result = t.read q at eq
  rw [eq]
  exact ⟨fun _ => exact_entry ok,absent ok⟩

theorem usable (ok : Indexed 0 t) (q : Bytes)
    (small : ∀ v, (q,v) ∈ entries t → v.length ≤ 1048576)
    (noAlias : ∀ k v, (k,v) ∈ entries t → key k = key q → k = q) :
    (prove q (some t)).answer.allowed q = true ∧ (prove q (some t)).valid = true := by
  refine ⟨?_,valid ok q⟩
  have mem := member t (key q)
  simp only [prove,answer]
  split
  · rename_i eq
    have pair : t.terminal (key q) = (q,(t.terminal (key q)).2) := Prod.ext eq rfl
    have hit : (q,(t.terminal (key q)).2) ∈ entries t := by
      rw [← pair]
      exact mem
    exact decide_eq_true (small _ hit)
  · rename_i diff
    exact decide_eq_true (fun same => diff (noAlias _ _ mem same))

theorem journal (ok : Indexed 0 t) (fits : t.count < 2^64) (es : List StateJournal.Event)
    (small : ∀ q ∈ StateJournal.needed es, ∀ v, (q,v) ∈ entries t → v.length ≤ 1048576)
    (noAlias : ∀ q ∈ StateJournal.needed es, ∀ k v, (k,v) ∈ entries t → key k = key q → k = q) :
    StateJournal.accepts (StatePoint.commitment (some t)) (StateOpening.openings (some t) es) es =
      true ↔ StateJournal.Valid (StatePoint.read (some t)) es := by
  exact StateReplay.exact fits (fun q mem => usable ok q (small q mem) (noAlias q mem))

end SoraSwap.StateIndex

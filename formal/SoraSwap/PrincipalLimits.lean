/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedBudget

/-! A finite, independently supplied book of resource limits. One ticket
covers one complete request and one verification key across all profiles.
Sum the entire batch before checking each limit. A burn charges both the
source wallet and the asset-wide burn limit. -/
namespace SoraSwap.PrincipalLimits
open Ledger (Asset Action Op)
open SigningBoundary (Seed)
open CanonicalRequest (Request)
open PostedHistory (Batch)
open SharedCheck (Keys request)

inductive Measure (n : Nat)
  | debit (i : Fin n)
  | mint
  | burn
  | register
  deriving DecidableEq

abbrev Bucket (n : Nat) := Asset × Measure n
abbrev Identity := Seed × Request

structure Ticket (n : Nat) where
  key : Seed
  request : Request
  limits : List (Bucket n × Nat)

variable {n : Nat}

def identity (t : Ticket n) : Identity := (t.key,t.request)

def limit (t : Ticket n) (u : Bucket n) := (t.limits.lookup u).getD 0

def metric : Measure n → Action n → Nat
  | .debit i => Ledger.debit i
  | .mint => Ledger.issued
  | .burn => Ledger.destroyed
  | .register => AssetHistory.registrations

def charge (u : Bucket n) (o : Op n) :=
  if o.asset = u.1 then metric u.2 o.action else 0

def affected (o : Op n) : List (Bucket n) :=
  match o.action with
  | .registerOnce => [(o.asset,.register)]
  | .transfer src _ _ => [(o.asset,.debit src)]
  | .mint .. => [(o.asset,.mint)]
  | .burn src _ => [(o.asset,.debit src),(o.asset,.burn)]

def cost (u : Bucket n) (ops : List (Op n)) :=
  (ops.map (charge u)).sum

def fits (t : Ticket n) (b : Batch n) :=
  (b.ops.flatMap affected).all fun u => decide (cost u b.ops ≤ limit t u)

def valid (book : List (Ticket n)) :=
  decide (book.map identity).Nodup &&
    book.all fun t => decide (t.limits.map Prod.fst).Nodup

def remove (book : List (Ticket n)) (id : Identity) :=
  book.filter fun t => decide (identity t ≠ id)

def consume (pk : Keys) (book : List (Ticket n)) (b : Batch n) : Option (List (Ticket n)) := do
  let id ← request pk b
  let ticket ← book.find? fun t => decide (identity t = id)
  if fits ticket b then return remove book id else none

def process (pk : Keys) (book : List (Ticket n)) (bs : List (Batch n)) :=
  PostedHistory.scan (consume pk) book bs

def run (pk : Keys) (book : List (Ticket n)) (bs : List (Batch n)) :=
  if valid book then process pk book bs else none

variable {pk : Keys} {book rest : List (Ticket n)} {b : Batch n} {bs : List (Batch n)}
    {o : Op n} {ops : List (Op n)} {t : Ticket n} {u : Bucket n}

theorem touches (pos : 0 < charge u o) : u ∈ affected o := by
  rcases u with ⟨a,m⟩
  rcases o with ⟨asset,act⟩
  by_cases eq : asset = a
  · subst asset
    cases m <;> cases act <;>
      simp [charge,metric,Ledger.debit,Ledger.issued,Ledger.destroyed,
        AssetHistory.registrations,affected] at pos ⊢ <;> split at pos <;> simp_all
  · simp [charge,eq] at pos

theorem relevant (pos : 0 < cost u ops) : u ∈ ops.flatMap affected := by
  induction ops with
  | nil => contradiction
  | cons x xs ih =>
    simp only [cost,List.map_cons,List.sum_cons] at pos
    rw [List.flatMap_cons,List.mem_append]
    by_cases h : 0 < charge u x
    · exact .inl (touches h)
    · exact .inr (ih (by unfold cost; omega))

theorem fits_iff : fits t b = true ↔ ∀ u, cost u b.ops ≤ limit t u := by
  simp only [fits,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok u
    by_cases h : 0 < cost u b.ops
    · exact ok u (relevant h)
    · omega
  · exact fun ok u _ => ok u

theorem absent (miss : u ∉ t.limits.map Prod.fst) : limit t u = 0 := by
  have h : List.lookup u t.limits = none := by
    refine List.lookup_eq_none_iff.mpr ?_
    intro p m
    exact bne_iff_ne.mpr (fun e => miss (List.mem_map.mpr ⟨p,m,e.symm⟩))
  simp [limit,h]

theorem debit (a : Asset) (i : Fin n) : cost (a,.debit i) ops = SharedBudget.gross a i ops := by
  rfl

theorem valid_iff : valid book = true ↔
    (book.map identity).Nodup ∧ ∀ t ∈ book, (t.limits.map Prod.fst).Nodup := by
  simp [valid]

theorem restrict (good : valid book = true) (sub : rest.Sublist book) : valid rest = true := by
  obtain ⟨ids,rows⟩ := valid_iff.mp good
  exact valid_iff.mpr ⟨ids.sublist (sub.map _),fun x m => rows x (sub.subset m)⟩

theorem value (good : valid book = true) (member : t ∈ book) {v : Nat}
    (line : (u,v) ∈ t.limits) : limit t u = v := by
  obtain ⟨l,r,pos⟩ := List.append_of_mem line
  have unique := (valid_iff.mp good).2 t member
  rw [pos,List.map_append,List.map_cons,List.nodup_append] at unique
  have hit : List.lookup u t.limits = some v := by
    refine List.lookup_eq_some_iff.mpr ⟨l,r,pos,?_⟩
    intro pair before
    exact bne_iff_ne.mpr (Ne.symm (unique.2.2 _ (List.mem_map_of_mem before) _ List.mem_cons_self))
  rw [limit,hit]; rfl

theorem isolated {l r : List (Ticket n)} (good : valid (l ++ t :: r) = true) :
    (∀ a ∈ l, identity a ≠ identity t) ∧ (∀ a ∈ r, identity a ≠ identity t) := by
  have unique := (valid_iff.mp good).1
  rw [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at unique
  exact ⟨fun a m => unique.2.2 _ (List.mem_map_of_mem m) _ List.mem_cons_self,
    fun a m eq => unique.2.1.1 (List.mem_map.mpr ⟨a,m,eq⟩)⟩

theorem exactRemoval {l r : List (Ticket n)} (good : valid (l ++ t :: r) = true) :
    remove (l ++ t :: r) (identity t) = l ++ r := by
  obtain ⟨pre,post⟩ := isolated good
  have unchanged (ys : List (Ticket n)) (no : ∀ a ∈ ys, identity a ≠ identity t) :
      remove ys (identity t) = ys :=
    List.filter_eq_self.mpr (fun a m => decide_eq_true (no a m))
  simp only [remove,List.filter_append,List.filter_cons,ne_eq,not_true_eq_false,
    decide_false,Bool.false_eq_true,ite_false]
  change remove l (identity t) ++ remove r (identity t) = l ++ r
  rw [unchanged l pre,unchanged r post]

theorem consume_iff (good : valid book = true) :
    consume pk book b = some rest ↔ ∃ t ∈ book, request pk b = some (identity t) ∧
      (∀ u, cost u b.ops ≤ limit t u) ∧ rest = remove book (identity t) := by
  simp only [consume,Bind.bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨id,tag,a,found,ok⟩
    have eq : identity a = id := of_decide_eq_true (show decide (identity a = id) = true from
      List.find?_some (p := fun t => decide (identity t = id)) found)
    subst id
    split at ok
    · exact ⟨a,List.mem_of_find?_eq_some found,tag,fits_iff.mp (by assumption),
        (Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨a,m,tag,h,rfl⟩
    refine ⟨_,tag,a,List.find?_eq_some_iff_append.mpr ⟨by simp,?_⟩,?_⟩
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem m
      exact ⟨l,r,rfl,fun u um => by simp [(isolated good).1 u um]⟩
    · simp [fits_iff.mpr h]

end SoraSwap.PrincipalLimits

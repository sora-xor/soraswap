/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedCheck

/-!
Incremental public-key preflight. Each interval is projected once.
Merging checks just the cross-interval conflicts, in both directions,
and uses the two previously certified decisions. These private summaries
still reveal activity, signed bytes and some complete requests.
-/
namespace SoraSwap.SharedStream

open SigningBoundary (Seed)
open CanonicalRequest (Request Bytes signed)
open SharedCheck (Keys)
open SignerAudit (Hashes Input inputs)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open MultiSigner (Step ledger)

variable {n : Nat} {p : Population}

inductive Observation where
  | exposure (key : Seed)
  | release (key : Seed) (message : Bytes) (browser : Option Request)
  deriving DecidableEq

structure Payment where
  key : Seed
  request : Request
  message : Bytes

def observed : Input n → Bool
  | .invoke _ => false
  | _ => true

def observe (pk : Keys) (sha : Hashes) : Input n → Option Observation
  | .exposure i => some (.exposure (pk i))
  | .release i q browser =>
    some (.release (pk i) (signed (sha i) q) (if browser then some q else none))
  | .invoke _ => none

def payment (pk : Keys) (sha : Hashes) (b : Batch n) : Option Payment :=
  b.tag.map fun (i,q) => ⟨pk i,q,signed (sha i) q⟩

/-- Keep first occurrence order for observations. Payments are never deduplicated. -/
def union (a b : List Observation) : List Observation :=
  a ++ b.filter fun x => decide (x ∉ a)

theorem member {a b : List Observation} {x : Observation} :
    x ∈ union a b ↔ x ∈ a ∨ x ∈ b := by
  simp only [union,List.mem_append,List.mem_filter,decide_eq_true_eq]
  grind

theorem union_assoc (a b c : List Observation) :
    union (union a b) c = union a (union b c) := by
  change (union a b) ++ c.filter (fun x => decide (x ∉ union a b)) = _
  have eq : (fun x => decide (x ∉ union a b)) =
      (fun x => decide (x ∉ a) && decide (x ∉ b)) := by
    funext x
    simp [member]
  rw [eq]
  simp only [union,List.filter_append,List.filter_filter,List.append_assoc]

private theorem fresh {a b : List Observation} (l : a.Nodup) (r : b.Nodup) :
    (union a b).Nodup := by
  refine List.nodup_append.mpr ⟨l,(List.filter_sublist ..).nodup r,?_⟩
  rintro x hx y hy rfl
  exact of_decide_eq_true (List.mem_filter.mp hy).2 hx

def unique : List Observation → List Observation
  | [] => []
  | x :: xs => union [x] (unique xs)

private theorem distinct (xs : List Observation) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih => exact fresh (by simp) ih

private theorem retained {x : Observation} {xs : List Observation} :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih => simp [unique,member,ih]

private theorem union_empty (b : List Observation) : union [] b = b := by
  unfold union
  rw [List.nil_append]
  exact List.filter_eq_self.mpr (by simp)

private theorem unique_append (a b : List Observation) :
    unique (a ++ b) = union (unique a) (unique b) := by
  induction a with
  | nil => exact (union_empty _).symm
  | cons x xs ih => simp only [List.cons_append,unique,ih,union_assoc]

def safe (p : Payment) : Observation → Bool
  | .exposure k => decide (k ≠ p.key)
  | .release k msg browser =>
    if k = p.key ∧ msg = p.message then decide (browser = some p.request)
    else true

def guard (ys : List Observation) (p : Option Payment) :=
  p.any fun q => ys.all (safe q)

def request (p : Option Payment) := p.map fun q => (q.key,q.request)
def message (p : Option Payment) := p.map fun q => (q.key,q.message)

def inspect (ys : List Observation) (ps : List (Option Payment)) :=
  ps.all (guard ys) && decide (ps.map request).Nodup && decide (ps.map message).Nodup

structure Summary where
  observations : List Observation
  payments : List (Option Payment)
  passed : Bool
  nodup : observations.Nodup
  computed : passed = inspect observations payments

def check (a : Summary) : Bool := a.passed

theorem ext {a b : Summary} (same : a.observations = b.observations)
    (posts : a.payments = b.payments) : a = b := by
  have ok : a.passed = b.passed := by rw [a.computed,b.computed,same,posts]
  cases a
  cases b
  congr

def empty : Summary := ⟨[],[],true,by simp,rfl⟩

def summary (pk : Keys) (sha : Hashes) (ys : List (Input n)) (bs : List (Batch n)) : Summary :=
  let obs := unique (ys.filterMap (observe pk sha))
  let pay := bs.map (payment pk sha)
  ⟨obs,pay,inspect obs pay,distinct _,rfl⟩

def actual (s : Ledger.State n) (xs : List (Step p n)) :=
  summary p.verification p.sha (inputs xs) (posted s xs)

private theorem omit_calls (pk : Keys) (sha : Hashes) (ys : List (Input n)) :
    (ys.filter observed).filterMap (observe pk sha) = ys.filterMap (observe pk sha) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => cases y <;> simp [List.filter_cons,List.filterMap_cons,observed,observe,ih]

theorem congruent (pk : Keys) (sha : Hashes) {ys zs : List (Input n)} {bs : List (Batch n)}
    (eq : ys.filter observed = zs.filter observed) :
    summary pk sha ys bs = summary pk sha zs bs := by
  refine ext ?_ rfl
  change unique (ys.filterMap (observe pk sha)) = unique (zs.filterMap (observe pk sha))
  rw [← omit_calls,eq,omit_calls]

private theorem safe_iff (pk : Keys) (sha : Hashes) (k : Nat) (q : Request)
    (y : Input n) :
    SharedCheck.safe pk sha k q y = true ↔
      ∀ x, observe pk sha y = some x → safe ⟨pk k,q,signed (sha k) q⟩ x = true := by
  cases y with
  | invoke | exposure => simp [SharedCheck.safe,observe,safe]
  | release i r browser => cases browser <;> simp [SharedCheck.safe,observe,safe]

private theorem guard_eq (pk : Keys) (sha : Hashes) (ys : List (Input n)) (b : Batch n) :
    guard (unique (ys.filterMap (observe pk sha))) (payment pk sha b) =
      SharedCheck.guard pk sha ys b := by
  cases tag : b.tag with
  | none => simp [guard,payment,tag,SharedCheck.guard]
  | some pair =>
    obtain ⟨k,q⟩ := pair
    rw [Bool.eq_iff_iff]
    simp only [guard,payment,SharedCheck.guard,tag,Option.any_some,Option.map_some,
      List.all_eq_true,retained,List.mem_filterMap,safe_iff]
    grind

theorem summary_check (pk : Keys) (sha : Hashes) (ys : List (Input n)) (bs : List (Batch n)) :
    check (summary pk sha ys bs) = SharedCheck.check pk sha ys bs := by
  have req : request ∘ payment pk sha = SharedCheck.request (n := n) pk := by
    funext b
    simp [request,payment,SharedCheck.request,Function.comp_def]
  have msg : message ∘ payment pk sha = SharedCheck.message (n := n) pk sha := by
    funext b
    simp [message,payment,SharedCheck.message,Function.comp_def]
  have test : guard (unique (ys.filterMap (observe pk sha))) ∘ payment pk sha =
      SharedCheck.guard pk sha ys := funext (guard_eq pk sha ys)
  simp only [summary,check,inspect,SharedCheck.check,List.map_map,List.all_map,req,msg,test]

theorem correct (s : Ledger.State n) (xs : List (Step p n)) :
    check (actual s xs) = SharedCheck.accepted s xs :=
  summary_check ..

private theorem guard_union (a b : List Observation) (q : Option Payment) :
    guard (union a b) q = (guard a q && guard b q) := by
  cases q with
  | none => rfl
  | some p =>
    rw [Bool.eq_iff_iff]
    simp only [guard,Option.any_some,List.all_eq_true,member,Bool.and_eq_true]
    grind

private theorem all_union (a b : List Observation) (ps : List (Option Payment)) :
    ps.all (guard (union a b)) = (ps.all (guard a) && ps.all (guard b)) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true,guard_union,Bool.and_eq_true]
  grind

private def separate {α : Type} [DecidableEq α]
    (f : Option Payment → α) (ps qs : List (Option Payment)) :=
  ps.all fun p => qs.all fun q => decide (f p ≠ f q)

private theorem separate_iff {α : Type} [DecidableEq α]
    (f : Option Payment → α) (ps qs : List (Option Payment)) :
    (ps.map f ++ qs.map f).Nodup ↔
      (ps.map f).Nodup ∧ (qs.map f).Nodup ∧ separate f ps qs = true := by
  simp only [List.nodup_append,List.mem_map,separate,List.all_eq_true,decide_eq_true_eq]
  grind

/-- Old observations are checked against new payments and conversely.
    Repeated requests and repeated signing messages are separate checks. -/
def compatible (a b : Summary) : Bool :=
  a.payments.all (guard b.observations) && b.payments.all (guard a.observations) &&
    separate request a.payments b.payments && separate message a.payments b.payments

private theorem incremental (a b : Summary) :
    (check a && check b && compatible a b) =
      inspect (union a.observations b.observations) (a.payments ++ b.payments) := by
  rw [Bool.eq_iff_iff]
  simp only [check,a.computed,b.computed,compatible,inspect,List.all_append,all_union,
    List.map_append,Bool.and_eq_true,decide_eq_true_eq,separate_iff]
  grind

def merge (a b : Summary) : Summary :=
  ⟨union a.observations b.observations,a.payments ++ b.payments,
    check a && check b && compatible a b,fresh a.nodup b.nodup,incremental a b⟩

theorem check_merge (a b : Summary) :
    check (merge a b) = (check a && check b && compatible a b) := rfl

theorem empty_merge (a : Summary) : merge empty a = a :=
  ext (union_empty _) rfl

theorem merge_empty (a : Summary) : merge a empty = a := by
  apply ext <;> simp [merge,empty,union]

theorem merge_assoc (a b c : Summary) : merge (merge a b) c = merge a (merge b c) :=
  ext (union_assoc ..) (List.append_assoc ..)

theorem summary_append (pk : Keys) (sha : Hashes) (ys zs : List (Input n))
    (bs cs : List (Batch n)) :
    summary pk sha (ys ++ zs) (bs ++ cs) =
      merge (summary pk sha ys bs) (summary pk sha zs cs) := by
  apply ext <;> simp only [summary,merge,List.filterMap_append,List.map_append,unique_append]

theorem actual_append (s : Ledger.State n) (l r : List (Step p n)) :
    actual s (l ++ r) = merge (actual s l) (actual (ledger s l) r) := by
  rw [actual,PostedHistory.append,show inputs (l ++ r) = inputs l ++ inputs r by simp [inputs]]
  exact summary_append ..

/-- A caller may submit completed interval summaries in any order.
    This concerns the preflight only. The ledger and the timing audit
    still use the actual order of calls and events. -/
def combine (parts : List Summary) : Summary := parts.foldl merge empty

private theorem fold (a : Summary) (parts : List Summary) :
    parts.foldl merge a = merge a (parts.foldr merge empty) := by
  induction parts generalizing a with
  | nil => exact (merge_empty _).symm
  | cons b bs ih => rw [List.foldl_cons,ih,merge_assoc,List.foldr_cons]

theorem combine_right (parts : List Summary) : combine parts = parts.foldr merge empty := by
  rw [combine,fold,empty_merge]

theorem combine_append (a b : List Summary) :
    combine (a ++ b) = merge (combine a) (combine b) := by
  rw [combine, List.foldl_append,fold _ b,← combine_right]
  rfl

theorem payments (parts : List Summary) :
    (combine parts).payments = parts.flatMap Summary.payments := by
  rw [combine_right]
  induction parts with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons,List.flatMap_cons,merge,ih]

theorem observations {x : Observation} {parts : List Summary} :
    x ∈ (combine parts).observations ↔ x ∈ parts.flatMap Summary.observations := by
  rw [combine_right]
  induction parts with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons,List.flatMap_cons,merge,member,ih,List.mem_append]

private theorem same_guard {a b : List Observation}
    (same : ∀ x, x ∈ a ↔ x ∈ b) : guard a = guard b := by
  funext p
  cases p with
  | none => rfl
  | some p =>
    rw [Bool.eq_iff_iff]
    simp only [guard,Option.any_some,List.all_eq_true,same]

theorem same_check {a b : Summary}
    (seen : ∀ x, x ∈ a.observations ↔ x ∈ b.observations)
    (posted : a.payments.Perm b.payments) : check a = check b := by
  rw [Bool.eq_iff_iff]
  simp only [check,a.computed,b.computed,inspect,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,same_guard seen,posted.mem_iff,(posted.map request).nodup_iff,
    (posted.map message).nodup_iff]

theorem permute {a b : List Summary} (same : a.Perm b) :
    check (combine a) = check (combine b) := by
  apply same_check
  · intro x
    rw [observations,observations]
    exact (same.flatMap_right _).mem_iff
  · rw [payments,payments]
    exact same.flatMap_right _

theorem check_comm (a b : Summary) : check (merge a b) = check (merge b a) := by
  simpa only [combine_right,List.foldr_cons,List.foldr_nil,merge_empty] using
    permute (List.Perm.swap b a [])

def intervals (s : Ledger.State n) : List (List (Step p n)) → List Summary
  | [] => []
  | l :: ls => actual s l :: intervals (ledger s l) ls

theorem partition (s : Ledger.State n) (parts : List (List (Step p n))) :
    combine (intervals s parts) = actual s parts.flatten := by
  induction parts generalizing s with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatten_cons,actual_append,intervals,combine_right,List.foldr_cons,← combine_right,ih]

theorem incremental_correct (s : Ledger.State n) (parts : List (List (Step p n)))
    {done : List Summary} (same : done.Perm (intervals s parts)) :
    check (combine done) = SharedCheck.accepted s parts.flatten := by
  rw [permute same,partition,correct]

theorem summary_member (pk : Keys) (sha : Hashes) (ys : List (Input n)) (bs : List (Batch n))
    (x : Observation) :
    x ∈ (summary pk sha ys bs).observations ↔ ∃ y ∈ ys, observe pk sha y = some x := by
  simp only [summary,retained,List.mem_filterMap]

theorem summary_posts (pk : Keys) (sha : Hashes) (ys : List (Input n)) (bs : List (Batch n)) :
    (summary pk sha ys bs).payments = bs.map (payment pk sha) := rfl

theorem untagged (a : Summary) (missing : none ∈ a.payments) : check a = false := by
  apply Bool.eq_false_iff.mpr
  rw [check,a.computed,inspect]
  intro ok
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    none missing
  contradiction

theorem check_append (pk : Keys) (sha : Hashes) (ys zs : List (Input n))
    (bs cs : List (Batch n)) :
    check (merge (summary pk sha ys bs) (summary pk sha zs cs)) =
      SharedCheck.check pk sha (ys ++ zs) (bs ++ cs) := by
  rw [← summary_append,summary_check]

/-- Supplying observations in a different order, even with repeated
    copies, preserves the Boolean result. Payment multiplicity matters. -/
theorem reorder (pk : Keys) (sha : Hashes) {ys zs : List (Input n)}
    {bs cs : List (Batch n)}
    (same : ∀ x, (∃ y ∈ ys, observe pk sha y = some x) ↔
      ∃ z ∈ zs, observe pk sha z = some x)
    (order : bs.Perm cs) :
    check (summary pk sha ys bs) = check (summary pk sha zs cs) := by
  apply same_check
  · intro x
    rw [summary_member,summary_member,same]
  · exact order.map _

end SoraSwap.SharedStream

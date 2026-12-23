/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPathRules

/-!
Separate the local checks on failed or empty calls from the checks on
posted operation kinds. A failure has no committed path. A successful
empty call must actually allow the empty word. Both have the same public
observation for a fixed entry.
-/
namespace SoraSwap.AssetPath
open AssetAccess (Entry Op Reach)
open AssetTrace (Invocation execute kind Mapped)

deriving instance DecidableEq for AssetAccess.Plan
deriving instance DecidableEq for Entry

variable {n : Nat} {entries : List Entry} {table : List Rule}
  {s t : Ledger.State n} {xs : List (Invocation n)} {x : Invocation n}

def kinds (ops : List (Ledger.Op n)) := ops.map fun o => kind o.action

def matchesRule (table : List Rule) (e : Entry) (ks : List Op) : Bool :=
  table.any fun r => decide (r.entry = e) && r.accept ks

abbrev Observation := Entry × List Op

def posted (s : Ledger.State n) (x : Invocation n) : Observation :=
  (x.entry, if (Ledger.run x.auth s x.ops).isSome then kinds x.ops else [])

def views (s : Ledger.State n) : List (Invocation n) → List Observation
  | [] => []
  | x :: xs => posted s x :: views (Ledger.commit x.auth s x.ops) xs

def review (table : List Rule) (obs : List Observation) : Bool :=
  obs.all fun v => if v.2.isEmpty then table.any (fun r => decide (r.entry = v.1))
    else matchesRule table v.1 v.2

def privateCheck (table : List Rule) (s : Ledger.State n) (x : Invocation n) : Bool :=
  match Ledger.run x.auth s x.ops with
  | none => (kinds x.ops).all (reached x.entry.plan)
  | some _ => if x.ops.isEmpty then matchesRule table x.entry [] else true

def internal (table : List Rule) (s : Ledger.State n) : List (Invocation n) → Bool
  | [] => true
  | x :: xs => privateCheck table s x && internal table (Ledger.commit x.auth s x.ops) xs

def audit (table : List Rule) (s : Ledger.State n) (xs : List (Invocation n)) : Bool :=
  internal table s xs && review table (views s xs)

theorem audit_cons {rest : List (Invocation n)} :
    audit table s (x :: rest) = true ↔
    (match Ledger.run x.auth s x.ops with
     | none => x.entry ∈ table.map Rule.entry ∧ ∀ o ∈ x.ops, Reach x.entry.plan (kind o.action)
     | some _ => matchesRule table x.entry (kinds x.ops) = true) ∧
    audit table (Ledger.commit x.auth s x.ops) rest = true := by
  simp only [audit,internal,privateCheck,review,views,posted,List.all_cons,Bool.and_eq_true]
  cases run : Ledger.run x.auth s x.ops with
  | none =>
    simp only [kinds,List.all_eq_true,List.mem_map,List.any_eq_true,
      decide_eq_true_eq,reached_iff,Option.isSome_none,Bool.false_eq_true,ite_false,
      List.isEmpty_nil,ite_true]
    grind
  | some t =>
    cases ops : x.ops with
    | nil =>
      simp only [kinds,List.map_nil,List.isEmpty_nil,ite_true,Option.isSome_some,
        List.any_eq_true,decide_eq_true_eq]
      have mem : matchesRule table x.entry [] = true → ∃ r ∈ table, r.entry = x.entry := by
        simp only [matchesRule,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        grind
      grind
    | cons o os =>
      simp only [kinds,List.map_cons,List.isEmpty_cons,Option.isSome_some,Bool.false_eq_true,
        ite_false,ite_true]
      grind

def Routed (table : List Rule) (x : Invocation n) : Prop :=
  ∃ r ∈ table, r.entry = x.entry ∧ ∃ word, Runs x.entry.name r.body word ∧
    kinds x.ops = word.map Site.kind

theorem matches_iff : matchesRule table x.entry (kinds x.ops) = true ↔ Routed table x := by
  simp only [matchesRule,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Rule.accept,
    accepts_iff,Routed]
  grind

theorem Certified.allowed (cert : Certified entries table) (h : Routed table x) :
    Allowed x.entry (kinds x.ops) := by
  obtain ⟨r,mem,eq,w,run,k⟩ := h
  rw [← eq,k]
  rw [← eq] at run
  exact Rule.allowed (List.all_eq_true.mp cert.checks _ mem) run

theorem Certified.mapped (cert : Certified entries table) (ok : audit table s xs = true) :
    Mapped entries xs := by
  induction xs generalizing s with
  | nil => simp [Mapped]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := audit_cons.mp ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [← cert.inventory]
      cases run : Ledger.run y.auth s y.ops with
      | none => rw [run] at first; exact first
      | some t =>
        rw [run] at first
        have routed := matches_iff.mp first
        have permitted := cert.allowed routed
        obtain ⟨r,inTable,same,_⟩ := routed
        exact ⟨List.mem_map.mpr ⟨r,inTable,same⟩,fun o seen =>
          permitted.mapped _ (List.mem_map.mpr ⟨o,seen,rfl⟩)⟩
    · exact ih rest y tail

theorem committed {a b : List (Invocation n)} (ok : audit table s xs = true)
    (split : xs = a ++ x :: b) (run : Ledger.run x.auth (execute s a) x.ops = some t) :
    Routed table x := by
  subst xs
  induction a generalizing s with
  | nil =>
    have first := (audit_cons.mp ok).1
    rw [execute] at run
    rw [run] at first
    exact matches_iff.mp first
  | cons y a ih => exact ih run (audit_cons.mp ok).2

def AtSite (table : List Rule) (x : Invocation n) (first : List (Ledger.Op n))
    (o : Ledger.Op n) (last : List (Ledger.Op n)) : Prop :=
  ∃ r ∈ table, r.entry = x.entry ∧ ∃ left site right,
    Runs x.entry.name r.body (left ++ site :: right) ∧
    site ∈ r.body.sites [x.entry.name] ∧ site.kind = kind o.action ∧
    left.map Site.kind = kinds first ∧ right.map Site.kind = kinds last ∧
    left.length = first.length ∧ right.length = last.length

theorem Routed.locate {first last : List (Ledger.Op n)} {o : Ledger.Op n} (h : Routed table x)
    (split : x.ops = first ++ o :: last) : AtSite table x first o last := by
  obtain ⟨r,mem,same,word,path,eq⟩ := h
  rw [split,kinds,List.map_append,List.map_cons] at eq
  obtain ⟨left,tail,rfl,l,t⟩ := List.map_eq_append_iff.mp eq.symm
  obtain ⟨site,right,rfl,k,g⟩ := List.map_eq_cons_iff.mp t
  exact ⟨r,mem,same,left,site,right,path,path.sites site (by simp),k,l,g,
    by simpa using congrArg List.length l,by simpa using congrArg List.length g⟩

end SoraSwap.AssetPath

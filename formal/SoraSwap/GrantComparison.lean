/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ComparedAssets
import SoraSwap.AssetReplay

/-!
The local comparison covers the ordered queue, not the host's eventual
authorization decision. Compare two executions of the same requests and
queues, allowing a different admission function for every invocation.
Only a grant at a reachable, otherwise legal instruction of a batch that
commits on one side can explain a difference in the observed results.
-/
namespace SoraSwap.GrantComparison
open Ledger (Admit State run step allowed commit)
open AssetAccess (Entry Imported Reach approved)
open AssetTrace (Mapped kind execute)
open SignedHistory (Call log)

variable {n : Nat} {a b : Admit n} {s t : State n} {ops : List (Ledger.Op n)}

/-- The successful side passes the entire suffix. The other side stops
    at this instruction, after the same successful prefix. -/
def Stops (a b : Admit n) (s : State n) (ops : List (Ledger.Op n)) (t : State n) :=
  run b s ops = none ∧
    ∃ pre o post u v, ops = pre ++ o :: post ∧
      run a s pre = some u ∧ run b s pre = some u ∧
      allowed u o.asset o.action = true ∧ a u o = true ∧ b u o = false ∧
      step a u o = some v ∧ step b u o = none ∧ run a v post = some t

theorem first_denial (ok : run a s ops = some t) (other : run b s ops ≠ some t) :
    Stops a b s ops t := by
  induction ops generalizing s with
  | nil => exact False.elim (other ok)
  | cons o rest ih =>
    obtain ⟨u, hit, tail⟩ := Option.bind_eq_some_iff.mp ok
    have grant := (Ledger.exact_step hit).1
    have legal : allowed s o.asset o.action = true := by
      cases h : allowed s o.asset o.action
      · simp [step, h] at hit
      · rfl
    cases denied : b s o with
    | false =>
      have blocked : step b s o = none := by simp [step, denied]
      exact ⟨by simp [run, blocked], [], o, rest, s, u, rfl, rfl, rfl, legal, grant,
        denied, hit, blocked, tail⟩
    | true =>
      have both : step b s o = some u := by
        unfold step at hit ⊢
        rw [grant] at hit
        rw [denied]
        exact hit
      simp only [run, both, Option.bind_some] at other
      obtain ⟨stop, pre, p, post, w, v, eq, left, right, info⟩ := ih tail other
      exact ⟨by simp [run, both, stop], o :: pre, p, post, w, v, by simp [eq],
        by simp [run, hit, left], by simp [run, both, right], info⟩

def withAuth (x : Call n) (auth : Admit n) : Call n :=
  { x with inv := { x.inv with auth } }

/-- Hold the public plan, signing tag and ordered instructions fixed.
    Host policies may differ, even between successive calls. -/
inductive Aligned : List (Call n) → List (Call n) → Prop where
  | empty : Aligned [] []
  | next {xs ys} (x : Call n) (auth : Admit n) : Aligned xs ys →
      Aligned (x :: xs) (withAuth x auth :: ys)

variable {xs ys : List (Call n)} {x : Call n}

def finish (s : State n) (xs : List (Call n)) := execute s (xs.map Call.inv)

def results (s : State n) : List (Call n) → List (Option (State n))
  | [] => []
  | x :: tail =>
    let r := run x.inv.auth s x.inv.ops
    r :: results (r.getD s) tail

def Same (s : State n) (xs ys : List (Call n)) :=
  results s xs = results s ys ∧ finish s xs = finish s ys ∧ log s xs = log s ys

private theorem prepend (one : run x.inv.auth s x.inv.ops = run b s x.inv.ops)
    (more : Same (commit x.inv.auth s x.inv.ops) xs ys) :
    Same s (x :: xs) (withAuth x b :: ys) := by
  simp only [Same, results, finish, List.map_cons, execute, commit, log, withAuth, ← one] at *
  cases h : run x.inv.auth s x.inv.ops <;> simp [h] at more ⊢ <;> exact more

private theorem advance (s : State n) (xs ys : List (Call n)) :
    results s (xs ++ ys) = results s xs ++ results (finish s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons head tail ih => simp only [List.cons_append, results, ih]; rfl

variable {bundle : List Entry} {compared : List String}

def Covered (bundle : List Entry) (compared : List String) (x : Call n) :=
  let e := x.inv.entry
  e ∈ bundle ∧ e.name ∈ compared ∧
  (∀ f, Imported e.plan f → f ∈ compared) ∧
  ∀ o ∈ x.inv.ops, Reach e.plan (kind o.action) ∧ AssetTrace.Attributed bundle e o

/-- All preceding calls have the same outcomes, final ledger and committed
    rows. Specify the exact request and the successful side at the first
    discrepancy. No restriction is needed on subsequent grant decisions. -/
def Conflict (bundle : List Entry) (compared : List String) (s : State n)
    (xs ys : List (Call n)) :=
  ∃ left right x b later rest t,
    xs = left ++ x :: later ∧ ys = right ++ withAuth x b :: rest ∧
    Aligned left right ∧ Same s left right ∧ Covered bundle compared x ∧
    let u := finish s left
    let a := x.inv.auth
    let queue := x.inv.ops
    (run a u queue = some t ∧ Stops a b u queue t) ∨
    (run b u queue = some t ∧ Stops b a u queue t)

private theorem compare_calls
    (policy : approved bundle = true)
    (complete : ComparedAssets.covers bundle compared = true)
    (paired : Aligned xs ys) (mapped : Mapped bundle (xs.map Call.inv)) (s : State n) :
    Same s xs ys ∨ Conflict bundle compared s xs ys := by
  induction paired generalizing s with
  | empty => exact .inl ⟨rfl,rfl,rfl⟩
  | @next xs ys x b _ ih =>
    by_cases one : run x.inv.auth s x.inv.ops = run b s x.inv.ops
    · have more : Mapped bundle (xs.map Call.inv) :=
        fun y hy => mapped y (.tail _ hy)
      rcases ih more (commit x.inv.auth s x.inv.ops) with same | diff
      · exact .inl (prepend one same)
      obtain ⟨l,r,y,c,later,rest,t,hl,hr,align,earlier,hit⟩ := diff
      exact .inr ⟨x :: l, withAuth x b :: r, y, c, later, rest, t,
        by simp [hl], by simp [hr], .next x b align, prepend one earlier, hit⟩
    · obtain ⟨member,path⟩ := mapped x.inv (.head _)
      obtain ⟨names,imports⟩ := ComparedAssets.covers_iff.mp complete
      have covered : Covered bundle compared x := by
        refine ⟨member, ?_, imports _ member, ?_⟩
        · rw [← names]
          exact List.mem_map.mpr ⟨x.inv.entry, member, rfl⟩
        · intro o mem
          have reaches := path o mem
          obtain ⟨_,mutableEntry,authorized,_,issuer⟩ :=
            ComparedAssets.checked policy complete _ member _ reaches
          exact ⟨reaches, member, mutableEntry,
            (AssetAccess.origins_iff _).mpr ⟨_,member,rfl,reaches⟩, authorized, issuer⟩
      right
      cases first : run x.inv.auth s x.inv.ops with
      | some t =>
        exact ⟨[], [], x, b, xs, ys, t, rfl, rfl, .empty, ⟨rfl,rfl,rfl⟩, covered,
          .inl ⟨first, first_denial first (fun h => one (first.trans h.symm))⟩⟩
      | none =>
        cases second : run b s x.inv.ops with
        | none => exact False.elim (one (first.trans second.symm))
        | some t =>
          exact ⟨[], [], x, b, xs, ys, t, rfl, rfl, .empty, ⟨rfl,rfl,rfl⟩, covered,
            .inr ⟨second, first_denial second (by simp [finish, execute, first])⟩⟩

theorem incompatible (same : Same s xs ys) (diff : Conflict bundle compared s xs ys) : False := by
  obtain ⟨l,r,x,b,later,rest,t,rfl,rfl,_,pre,_,cause⟩ := diff
  have eq := same.1
  rw [advance, advance s r, ← pre.1, ← pre.2.1] at eq
  have first := (List.cons.inj (List.append_cancel_left eq)).1
  change run x.inv.auth (finish s l) x.inv.ops = run b (finish s l) x.inv.ops at first
  rcases cause with ⟨win,lose,_⟩ | ⟨win,lose,_⟩
  · rw [win,lose] at first
    contradiction
  · rw [win,lose] at first
    contradiction

def Checked (bundle : List Entry) (compared : List String) :=
  ∀ {n : Nat} (s : State n) (xs ys : List (Call n)),
    Aligned xs ys → Mapped bundle (xs.map Call.inv) →
    (Same s xs ys ↔ ¬ Conflict bundle compared s xs ys)

theorem checked (policy : approved bundle = true)
    (complete : ComparedAssets.covers bundle compared = true) : Checked bundle compared := by
  intro n s xs ys paired mapped
  exact ⟨incompatible, (compare_calls policy complete paired mapped s).resolve_right⟩

/-- Only consult policies at the actual opening ledger of each left-hand
    call and after successful prefixes of that call. No agreement is
    required at instructions the ledger would reject anyway. -/
def Agree (s : State n) (xs ys : List (Call n)) :=
  ∀ left right x b later rest,
    xs = left ++ x :: later → ys = right ++ withAuth x b :: rest → Aligned left right →
    ∀ pre o post u, x.inv.ops = pre ++ o :: post →
      run x.inv.auth (finish s left) pre = some u → allowed u o.asset o.action = true →
      x.inv.auth u o = b u o

theorem identical (proof : Checked bundle compared)
    (paired : Aligned xs ys) (mapped : Mapped bundle (xs.map Call.inv)) (agree : Agree s xs ys) :
    Same s xs ys := by
  apply (proof s xs ys paired mapped).mpr
  rintro ⟨l,r,y,c,later,rest,_,left,right,aligned,_,_,diff⟩
  have equal := agree l r y c later rest left right aligned
  rcases diff with ⟨_,_,pre,o,post,u,_,ops,ok,_,legal,yes,no,_⟩ |
    ⟨_,_,pre,o,post,u,_,ops,_,ok,legal,yes,no,_⟩
  · exact Bool.noConfusion (yes.symm.trans ((equal pre o post u ops ok legal).trans no))
  · exact Bool.noConfusion (no.symm.trans ((equal pre o post u ops ok legal).trans yes))

/-- A row in either log has the same position in both, even if its
    operation and tag occur more than once. Each execution must supply
    its own admission witness for that occurrence. -/
def Positions (bundle : List Entry) :=
  ∀ {n : Nat} (s : State n) (xs ys : List (Call n)),
    Aligned xs ys → Mapped bundle (xs.map Call.inv) → Agree s xs ys →
    Same s xs ys ∧ ∀ before row after, log s xs = before ++ row :: after →
      AssetTrace.Attributed bundle row.entry row.op ∧
      AssetReplay.AdmittedAt s xs before row after ∧ AssetReplay.AdmittedAt s ys before row after

theorem positions (replay : AssetReplay.Checked bundle) (proof : Checked bundle compared) :
    Positions bundle := by
  intro n s xs ys paired mapped agree
  have same := identical proof paired mapped agree
  refine ⟨same, ?_⟩
  intro before row after atRow
  obtain ⟨attr,left⟩ := (replay s xs mapped).2.2 before row after atRow
  exact ⟨attr,left,AssetReplay.atPosition (same.2.2.symm.trans atRow)⟩

end SoraSwap.GrantComparison

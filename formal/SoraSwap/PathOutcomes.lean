/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathJournal
import SoraSwap.PathCensus

/-!
What can an observer infer about the success of each asset batch?
Keep the opening state, every published entry, the complete journal
and the state after each invocation fixed. This concerns the private
path audit. The constructed attempts need not be signed or priced.
-/
namespace SoraSwap.PathOutcomes
open AssetAccess (Entry Op Reach)
open AssetTrace (Invocation kind execute)
open AssetPath (Rule Observation Site Live posted views audit Routed kinds)
open AssetHistory (journal)
open PathCounts (Checked permits)

variable {n : Nat} {entries : List Entry} {table : List Rule} {s : Ledger.State n}
  {x : Invocation n} {xs ys : List (Invocation n)} {e : Entry} {v : Observation}
  {flags : List Bool} {b : Bool}

def Possible (v : Observation) (b : Bool) : Prop :=
  if b then permits v.1.name v.2 = true
  else v.2 = [] ∧ ∃ op, Reach v.1.plan op

def Fits : List Observation → List Bool → Prop
  | [], [] => True
  | v :: vs, b :: bs => Possible v b ∧ Fits vs bs
  | _, _ => False

def outcomes (s : Ledger.State n) : List (Invocation n) → List Bool
  | [] => []
  | x :: xs => (Ledger.run x.auth s x.ops).isSome ::
      outcomes (Ledger.commit x.auth s x.ops) xs

def states (s : Ledger.State n) : List (Invocation n) → List (Ledger.State n)
  | [] => []
  | x :: xs =>
    let next := Ledger.commit x.auth s x.ops
    next :: states next xs

def chunk (s : Ledger.State n) (x : Invocation n) :=
  if (Ledger.run x.auth s x.ops).isSome then x.ops.map (x.entry, ·) else []

theorem journal_cons :
    journal s (x :: xs) = chunk s x ++ journal (Ledger.commit x.auth s x.ops) xs := by
  cases h : Ledger.run x.auth s x.ops <;> simp [journal,chunk,Ledger.commit,h]

theorem empty (zero : (posted s x).2 = []) :
    Ledger.commit x.auth s x.ops = s ∧ chunk s x = [] := by
  cases run : Ledger.run x.auth s x.ops with
  | none => simp [Ledger.commit,chunk,run]
  | some t =>
    have eq : x.ops = [] := by simpa [posted,run,kinds] using zero
    rw [eq] at run
    simp [Ledger.commit,chunk,eq,Ledger.run]

theorem possible (c : Checked entries table) (ok : audit table s (x :: xs) = true) :
    Possible (posted s x) (Ledger.run x.auth s x.ops).isSome := by
  cases h : Ledger.run x.auth s x.ops with
  | none =>
    have reaches := (c.routes.mapped ok x List.mem_cons_self).2
    have someOp : ∃ o, o ∈ x.ops := by
      cases ops : x.ops with
      | nil => rw [ops] at h; contradiction
      | cons o rest => exact ⟨o,List.mem_cons_self⟩
    obtain ⟨o,mem⟩ := someOp
    exact ⟨by simp [posted,h],_,reaches _ mem⟩
  | some t =>
    have hit := (AssetPath.audit_cons.mp ok).1
    rw [h] at hit
    simpa [Possible,posted,h] using ((c.matches ..).mp hit).2

theorem fits (c : Checked entries table) (ok : audit table s xs = true) :
    Fits (views s xs) (outcomes s xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨possible c ok,ih (AssetPath.audit_cons.mp ok).2⟩

/-- Witness for a rejected batch. Use an entire word of reachable
    kinds. Admission rejects the first instruction regardless of amount. -/
def instruction (i : Fin n) (op : Op) : Ledger.Op n :=
  ⟨0,match op with
    | .register => .registerOnce
    | .transfer => .transfer i i 1
    | .mint => .mint i 1
    | .burn => .burn i 1⟩

theorem rejected (i : Fin n) (live : Live entries table) (mem : e ∈ entries)
    (hit : ∃ op, Reach e.plan op) (s : Ledger.State n) :
    ∃ y : Invocation n, y.entry = e ∧ Routed table y ∧ Ledger.run y.auth s y.ops = none := by
  obtain ⟨op,reaches⟩ := hit
  obtain ⟨r,seen,eq,w,path,inside⟩ := (live _ mem _).mp reaches
  let y : Invocation n := ⟨e,fun _ _ => false,(w.map Site.kind).map (instruction i)⟩
  refine ⟨y,rfl,⟨r,seen,eq,w,path,?_⟩,?_⟩
  · have idOp : (fun a => kind (instruction i a).action) = id := by
      funext a; cases a <;> rfl
    change kinds ((w.map Site.kind).map (instruction i)) = _
    rw [kinds,List.map_map,Function.comp_def,idOp,List.map_id]
  · dsimp only [y]
    cases w with
    | nil => contradiction
    | cons => rfl

structure Replacement (table : List Rule) (s : Ledger.State n) (x y : Invocation n)
    (b : Bool) : Prop where
  routed : Routed table y
  choice : (Ledger.run y.auth s y.ops).isSome = b
  receipt : posted s y = posted s x
  ledger : Ledger.commit y.auth s y.ops = Ledger.commit x.auth s x.ops
  rows : chunk s y = chunk s x

theorem choose (i : Fin n) (c : Checked entries table) (live : Live entries table)
    (ok : audit table s (x :: xs) = true) (want : Possible (posted s x) b) :
    ∃ y, Replacement table s x y b := by
  have mem := (c.routes.mapped ok x List.mem_cons_self).1
  cases b with
  | false =>
    obtain ⟨zero,hit⟩ := want
    obtain ⟨next,rows⟩ := empty zero
    obtain ⟨y,eq,routed,failed⟩ := rejected i live mem hit s
    refine ⟨y,routed,by rw [failed]; rfl,Prod.ext eq ?_,?_,?_⟩
    · rw [zero]; simp [posted,failed]
    · rw [next]; simp [Ledger.commit,failed]
    · rw [rows]; simp [chunk,failed]
  | true =>
    by_cases zero : (posted s x).2 = []
    · obtain ⟨next,rows⟩ := empty zero
      have allow : permits x.entry.name (posted s x).2 = true := want
      rw [zero] at allow
      let y : Invocation n := ⟨x.entry,x.auth,[]⟩
      exact ⟨y,AssetPath.matches_iff.mp ((c.matches ..).mpr ⟨mem,allow⟩),rfl,
        Prod.ext rfl zero.symm,next.symm,rows.symm⟩
    cases h : Ledger.run x.auth s x.ops with
    | none => simp [posted,h] at zero
    | some t =>
      have accept := (AssetPath.audit_cons.mp ok).1
      rw [h] at accept
      exact ⟨x,AssetPath.matches_iff.mp accept,by rw [h]; rfl,rfl,rfl,rfl⟩

theorem accepted (c : Checked entries table) (path : Routed table x)
    (tail : audit table (Ledger.commit x.auth s x.ops) xs = true) :
    audit table s (x :: xs) = true := by
  refine AssetPath.audit_cons.mpr ⟨?_,tail⟩
  cases Ledger.run x.auth s x.ops with
  | some t => exact AssetPath.matches_iff.mpr path
  | none =>
    have allowed := c.routes.allowed path
    obtain ⟨r,mem,eq,_⟩ := path
    exact ⟨List.mem_map.mpr ⟨r,mem,eq⟩,fun o seen =>
      allowed.mapped _ (List.mem_map.mpr ⟨o,seen,rfl⟩)⟩

structure Witness (table : List Rule) (s : Ledger.State n) (xs ys : List (Invocation n))
    (flags : List Bool) : Prop where
  reviewed : audit table s ys = true
  paths : ∀ y ∈ ys, Routed table y
  choices : outcomes s ys = flags
  receipts : views s ys = views s xs
  postedRows : journal s ys = journal s xs
  snapshots : states s ys = states s xs
  closing : execute s ys = execute s xs

/-- Every choice of ambiguous outcomes is independently realizable,
    even with every hidden attempted word required to follow a path. -/
theorem exact (i : Fin n) (c : Checked entries table) (live : Live entries table)
    (ok : audit table s xs = true) :
    Fits (views s xs) flags ↔ ∃ ys, Witness table s xs ys flags := by
  refine ⟨?_,?_⟩
  · intro want
    induction xs generalizing s flags with
    | nil =>
      cases flags with
      | nil => exact ⟨[],ok,by simp,rfl,rfl,rfl,rfl,rfl⟩
      | cons => contradiction
    | cons x xs ih =>
      cases flags with
      | nil => contradiction
      | cons b bs =>
        obtain ⟨here,later⟩ := want
        obtain ⟨y,hy⟩ := choose i c live ok here
        obtain ⟨ys,hs⟩ := ih (AssetPath.audit_cons.mp ok).2 later
        refine ⟨y :: ys,accepted c hy.routed (by rw [hy.ledger]; exact hs.reviewed),
          ?_,?_,?_,?_,?_,?_⟩
        · intro z mem
          rcases List.mem_cons.mp mem with rfl|tail
          · exact hy.routed
          · exact hs.paths z tail
        · rw [outcomes,hy.choice,hy.ledger,hs.choices]
        · rw [views,views,hy.receipt,hy.ledger,hs.receipts]
        · rw [journal_cons,journal_cons,hy.rows,hy.ledger,hs.postedRows]
        · simp only [states,hy.ledger,hs.snapshots]
        · rw [execute,execute,hy.ledger,hs.closing]
  rintro ⟨ys,h⟩
  rw [← h.receipts,← h.choices]
  exact fits c h.reviewed

/-- Only entry names and whether a payment was posted are needed for
    the success flags. Neither amounts nor the bridge bit are read. -/
def summary (v : Observation) := (v.1.name,v.2.isEmpty)

def allows (item : String × Bool) (b : Bool) :=
  if item.2 then
    if b then permits item.1 [] else PathCounts.expected item.1 != PathIntervals.point 0
  else b

def accepts : List (String × Bool) → List Bool → Bool
  | [], [] => true
  | v :: vs, b :: bs => allows v b && accepts vs bs
  | _, _ => false

theorem allows_iff (c : Checked entries table) (live : Live entries table)
    (ok : PathReceipt.check entries v = true) :
    allows (summary v) b = true ↔ Possible v b := by
  obtain ⟨mem,valid⟩ := PathReceipt.checked.mp ok
  have reachable := PathCensus.reach_iff c live mem
  unfold PathCensus.writes at reachable
  cases b
  · simp [allows,summary,Possible,reachable]
  by_cases nil : v.2 = []
  · simp [allows,summary,Possible,nil]
  simp [allows,summary,Possible,nil,valid.resolve_left nil]

theorem accepts_iff {vs : List Observation} (c : Checked entries table)
    (live : Live entries table) (ok : PathReceipt.review entries vs = true) :
    accepts (vs.map summary) flags = true ↔ Fits vs flags := by
  unfold PathReceipt.review at ok
  induction vs generalizing flags with
  | nil => cases flags <;> simp [accepts,Fits]
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases flags <;> simp [accepts,Fits,allows_iff c live ok.1,ih ok.2]

theorem ambiguous :
    (allows (summary v) true = true ∧ allows (summary v) false = true) ↔
      v.2 = [] ∧ PathCensus.optional v.1 = true := by
  by_cases zero : v.2 = [] <;>
    simp [allows,summary,zero,PathCensus.optional,PathCensus.writes,and_comm]

def Classified (entries : List Entry) (table : List Rule) :=
  (entries.filter PathCensus.quiet).length = 283 ∧
  (entries.filter PathCensus.required).length = 23 ∧
  (entries.filter PathCensus.optional).length = 64 ∧
  ∀ {n : Nat}, Fin n → ∀ (s : Ledger.State n) xs, audit table s xs = true → ∀ flags,
    accepts ((views s xs).map summary) flags = true ↔ ∃ ys, Witness table s xs ys flags

theorem classified (c : Checked entries table) (live : Live entries table)
    (size : entries.length = 370) : Classified entries table := by
  obtain ⟨quiet,required,optional⟩ := PathCensus.totals c size
  refine ⟨quiet,required,optional,?_⟩
  intro n i s xs ok flags
  have pass : PathReceipt.review entries (views s xs) = true := by
    rw [PathReceipt.equivalent c]
    exact (Bool.and_eq_true_iff.mp ok).2
  rw [accepts_iff c live pass,exact i c live ok]

end SoraSwap.PathOutcomes

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Retention

/-! Read accounting on a successful view or recoverable nested error.
The input is the cumulative access log at child exit. A logical key
and a scoped physical path occupy different sets. Only entries added
since the snapshot are charged again after restoring the old counters.
This models a 64-bit host with an active, well-nested journal. -/
namespace SoraSwap.CodeC10RollbackReads
open CodeC10Retention (Counts Status maximum overhead sat Below Fits cost)

structure Reads where
  keys : List String
  paths : List String
  deriving DecidableEq, Repr

def fresh (old seen : List String) :=
  (seen.filter fun k => k ∉ old).eraseDups

def delta (old seen : Reads) : Reads :=
  ⟨fresh old.keys seen.keys,fresh old.paths seen.paths⟩

theorem membership (old seen : List String) (key : String) :
    key ∈ fresh old seen ↔ key ∈ seen ∧ key ∉ old := by simp [fresh]

private theorem unique (xs : List String) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons k ks =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,unique _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def Changes (old seen d : Reads) :=
  d.keys.Nodup ∧ d.paths.Nodup ∧
  (∀ k, k ∈ d.keys ↔ k ∈ seen.keys ∧ k ∉ old.keys) ∧
  (∀ p, p ∈ d.paths ↔ p ∈ seen.paths ∧ p ∉ old.paths)

theorem distinct (old seen : Reads) : Changes old seen (delta old seen) :=
  ⟨unique _,unique _,membership _ _,membership _ _⟩

-- On branches that can return successfully, descendants either commit
-- or preserve reads. For each active frame the live set is the union
-- of its snapshot and additions already recorded in that journal.
def insert (old added : List String) (k : String) :=
  if k ∈ old ∨ k ∈ added then added else k :: added

private theorem entries (old seen added : List String) (unique : added.Nodup) :
    (seen.foldl (insert old) added).Nodup ∧
    ∀ k, k ∈ seen.foldl (insert old) added ↔ k ∈ added ∨ (k ∈ seen ∧ k ∉ old) := by
  induction seen generalizing added with
  | nil => simp [unique]
  | cons k ks ih =>
    have next : (insert old added k).Nodup := by
      unfold insert
      split
      · exact unique
      · exact List.nodup_cons.mpr ⟨by grind,unique⟩
    obtain ⟨distinct,mem⟩ := ih _ next
    rw [List.foldl_cons]
    refine ⟨distinct,fun a => ?_⟩
    rw [mem,List.mem_cons]
    unfold insert
    split <;> grind

def journal (old events : Reads) : Reads :=
  ⟨events.keys.foldl (insert old.keys) [],events.paths.foldl (insert old.paths) []⟩

def observedReads (old events : Reads) : Reads :=
  ⟨old.keys ++ events.keys,old.paths ++ events.paths⟩

theorem recorded (old events : Reads) :
    Changes old (observedReads old events) (journal old events) := by
  obtain ⟨ks,keys⟩ := entries old.keys events.keys [] (by simp)
  obtain ⟨ps,paths⟩ := entries old.paths events.paths [] (by simp)
  refine ⟨ks,ps,fun k => ?_,fun p => ?_⟩
  · simp [journal,observedReads,keys]; grind
  · simp [journal,observedReads,paths]; grind

def widths (d : Reads) := (d.keys ++ d.paths).map String.utf8ByteSize

-- The host folds over the two ordered sets. An enumeration in a
-- different order must produce the same charge.
theorem independent {old seen d : Reads} (journal : Changes old seen d) :
    (widths d).Perm (widths (delta old seen)) := by
  have ok := distinct old seen
  have keys := (List.perm_ext_iff_of_nodup journal.1 ok.1).mpr fun k =>
    (journal.2.2.1 k).trans (ok.2.2.1 k).symm
  have paths := (List.perm_ext_iff_of_nodup journal.2.1 ok.2.1).mpr fun k =>
    (journal.2.2.2 k).trans (ok.2.2.2 k).symm
  exact (keys.append paths).map _

def charge (used : Counts) (d : Reads) : Counts :=
  let items := sat (d.keys.length + d.paths.length)
  let bytes := (widths d).foldl (fun total n => sat (total + sat (n + overhead))) 0
  ⟨sat (used.items + items),sat (used.bytes + bytes)⟩

def capped (n : Counts) : Counts := ⟨sat n.items,sat n.bytes⟩

private theorem accumulated (ns : List Nat) (start : Nat) (bound : start ≤ maximum) :
    ns.foldl (fun total n => sat (total + sat (n + overhead))) start =
      sat (start + ns.sum + overhead * ns.length) := by
  induction ns generalizing start with
  | nil => simp [sat,Nat.min_eq_right bound]
  | cons n ns ih =>
    rw [List.foldl_cons,ih (sat (start + sat (n + overhead))) (Nat.min_le_left ..),List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold sat
    omega

theorem accounting (used : Counts) (d : Reads) :
    charge used d = capped (cost used (widths d)) := by
  simp only [charge,accumulated _ 0 (Nat.zero_le _),capped,cost,Counts.mk.injEq]
  have h : (widths d).length = d.keys.length + d.paths.length := by simp [widths]
  unfold sat
  constructor <;> omega

private theorem sameSum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem journalCost {old seen d : Reads} (journal : Changes old seen d) (used : Counts) :
    charge used d = charge used (delta old seen) := by
  have eq := independent journal
  rw [accounting,accounting,cost,cost,eq.length_eq,sameSum eq]

inductive Refusal where
  | items (attempted limit : Nat)
  | bytes (attempted limit : Nat)
  deriving DecidableEq, Repr

-- Item count is checked first. Neither counter changes on a failure.
def over (limit attempted : Counts) : Option Refusal :=
  if attempted.items > limit.items then some (.items attempted.items limit.items)
  else if attempted.bytes > limit.bytes then some (.bytes attempted.bytes limit.bytes)
  else none

theorem room (limit n : Counts) : over limit n = none ↔ Fits limit n := by
  unfold over Fits
  split
  · simp; omega
  split <;> simp <;> omega

theorem fits {limit : Counts} (finite : Below limit) (used : Counts) (d : Reads) :
    over limit (charge used d) = none ↔ Fits limit (cost used (widths d)) := by
  rw [accounting,room]
  simp only [capped,Fits,CodeC10Retention.small finite.1,CodeC10Retention.small finite.2]

structure Snapshot where
  reads : Reads
  used : Counts
  violation : Option Refusal := none
  deriving DecidableEq, Repr

structure State extends Snapshot where
  complete : Bool := true
  measurementFailed : Bool := false
  deriving DecidableEq, Repr

def State.status (s : State) : Status := ⟨s.used,s.violation.isSome || s.measurementFailed⟩

def carry (child : State) := if child.complete then none else child.violation

-- The live measurement failure and path completeness are not restored
-- from the snapshot. The old violation has priority, then a new budget
-- violation, then the child's refusal if its read log was incomplete.
def finish (limit : Counts) (before : Snapshot) (child : State) : State :=
  let initial := {child with used := before.used, violation := before.violation}
  if before.violation.isSome then initial
  else if child.measurementFailed then {initial with complete := false, violation := carry child}
  else
    let n := charge before.used (delta before.reads child.reads)
    match over limit n with
    | some reason => {initial with complete := false, violation := some reason}
    | none => {initial with used := n, violation := carry child}

def total (before : Snapshot) (child : State) :=
  cost before.used (widths (delta before.reads child.reads))

variable {limit : Counts} {before : Snapshot} {child : State} {reason : Refusal}

theorem retained (limit : Counts) (before : Snapshot) (child : State) :
    (finish limit before child).reads = child.reads ∧
    (finish limit before child).measurementFailed = child.measurementFailed := by
  unfold finish
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  split <;> exact ⟨rfl,rfl⟩

theorem latched (old : before.violation = some reason) :
    finish limit before child = {child with used := before.used, violation := some reason} := by
  simp [finish,old]

theorem unmeasured (openS : before.violation = none) (bad : child.measurementFailed = true) :
    (finish limit before child).status = ⟨before.used,true⟩ ∧
    (finish limit before child).complete = false := by
  simp [finish,openS,bad,State.status]

theorem refused (openS : before.violation = none) (measured : child.measurementFailed = false)
    (bad : over limit (charge before.used (delta before.reads child.reads)) = some reason) :
    finish limit before child =
      {child with used := before.used, violation := some reason, complete := false} := by
  simp [finish,openS,measured,bad]

theorem inherited (incomplete : child.complete = false) (bad : child.violation = some reason) :
    (finish limit before child).violation.isSome = true := by
  unfold finish
  dsimp only
  split
  · assumption
  split
  · simp [carry,incomplete,bad]
  split <;> simp [carry,incomplete,bad]

theorem success (finite : Below limit) (openS : before.violation = none)
    (measured : child.measurementFailed = false) (enough : Fits limit (total before child)) :
    finish limit before child =
      {child with used := total before child, violation := carry child} := by
  have ok := (fits finite before.used (delta before.reads child.reads)).mpr enough
  have eq : charge before.used (delta before.reads child.reads) = total before child := by
    rw [accounting]
    change capped (total before child) = total before child
    have a := Nat.le_trans enough.1 (Nat.le_of_lt finite.1)
    have b := Nat.le_trans enough.2 (Nat.le_of_lt finite.2)
    simp [capped,sat,Nat.min_eq_right a,Nat.min_eq_right b]
  rw [eq] at ok
  simp [finish,openS,measured,ok,eq]

theorem exact (finite : Below limit) :
    (finish limit before child).status.refused = false ↔
      before.violation = none ∧ child.measurementFailed = false ∧
      Fits limit (total before child) ∧ (child.complete = true ∨ child.violation = none) := by
  rw [total,← fits finite]
  cases h : before.violation <;> cases m : child.measurementFailed <;>
    cases b : over limit (charge before.used (delta before.reads child.reads)) <;>
      simp [finish,State.status,h,m,b,carry]
  cases child.complete <;> simp

theorem tooLarge (finite : Below limit) (openS : before.violation = none)
    (measured : child.measurementFailed = false) (bad : ¬Fits limit (total before child)) :
    (finish limit before child).status = ⟨before.used,true⟩ ∧
    (finish limit before child).complete = false := by
  cases h : over limit (charge before.used (delta before.reads child.reads)) with
  | none => exact False.elim (bad ((fits finite _ _).mp h))
  | some why => rw [refused openS measured h]; exact ⟨rfl,rfl⟩

theorem accepted (finite : Below limit) (ok : (finish limit before child).status.refused = false) :
    (finish limit before child).used = total before child ∧
      (finish limit before child).complete = child.complete := by
  obtain ⟨a,b,c,_⟩ := (exact finite).mp ok
  rw [success finite a b c]
  exact ⟨rfl,rfl⟩

private def prior : Snapshot := {reads := ⟨["old"],["a/old"]⟩, used := ⟨2,100⟩}
private def observed : State :=
  {reads := ⟨["old","é","é"],["a/old","é","p","p"]⟩, used := ⟨12,900⟩}

-- The same two-byte key is charged once in each namespace. The third
-- entry is one byte. Child instruction costs disappear on rollback.
theorem distinctRecharge :
    delta prior.reads observed.reads = ⟨["é"],["é","p"]⟩ ∧
    (finish ⟨5,297⟩ prior observed).status = ⟨⟨5,297⟩,false⟩ ∧
    (finish ⟨5,296⟩ prior observed).violation = some (.bytes 297 296) ∧
    (finish ⟨5,296⟩ prior observed).used = prior.used := by decide +kernel

-- Item failure wins when both counters saturate. At the full u64
-- ceiling the host accepts the saturated figures.
theorem saturated :
    let limit : Counts := ⟨maximum-1,maximum-1⟩
    let full : Counts := ⟨maximum,maximum⟩
    let start := {prior with used := limit}
    (finish limit start observed).violation = some (.items maximum (maximum-1)) ∧
    (finish limit start observed).status = ⟨limit,true⟩ ∧
    (finish full start observed).status = ⟨full,false⟩ := by decide +kernel

-- An incomplete read log carries its child refusal past a successful
-- recharge. Earlier failures, including recharge failure, take priority.
theorem firstFailure :
    let lost := {observed with complete := false, violation := some (.items 9 8)}
    let closed := {prior with violation := some (.bytes 120 119)}
    (finish ⟨5,297⟩ prior lost).violation = some (.items 9 8) ∧
    (finish ⟨5,297⟩ prior lost).used = ⟨5,297⟩ ∧
    (finish ⟨5,296⟩ prior lost).violation = some (.bytes 297 296) ∧
    (finish ⟨5,297⟩ closed lost).violation = closed.violation ∧
    (finish ⟨5,297⟩ closed lost).used = closed.used ∧
    (finish ⟨5,297⟩ prior {lost with complete := true}).status.refused = false := by
  decide +kernel

end SoraSwap.CodeC10RollbackReads

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedReplay
import SoraSwap.CodeSeedAdmin

/-! Fresh initialization and control of the C10 executor. Host administration,
resolution of the pool's account and acceptance of a proposed modification
are separate inputs. Rights are indexed by the complete permission payload. -/
namespace SoraSwap.CodeC10SeedAdmin
open CodeImage (File)
open CodeSeedGuards (select)
open CodeSeedDecode (effects shape)
open CodeC10SeedReplay (inspect actual decode decoded)
open CodeSeedSpec (spec)
open CodeSeedAdmin (Store Config Assignment init valid initial storage assign unpack roundtrip
  Separated Host Request gate input attach Outcome interpret expected CanSet CanChange proposal Book Call)

variable {n : Nat} {f : File} {c : Config n}

def writes (file : File) (c : Config n) : Option (List (Assignment n)) := do
  let .boot ← decode file (init c) | none
  (shape .boot).log.mapM (assign c)

def deploy (file : File) (c : Config n) (prior : Option (Store n)) :=
  match prior with
  | some _ => none
  | none => (writes file c).bind unpack

theorem ordered (ok : CodeC10SeedProgram.check f = true) (h : Separated c) :
    ∃ r, inspect f (init c) = some r ∧ r.final = .returned [.raw 0] ∧
      (effects r).log.mapM (assign c) = some (storage (initial c)) ∧
      writes f c = some (storage (initial c)) := by
  rw [actual ok,writes,decoded ok,(valid c).2 h]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem rejected (ok : CodeC10SeedProgram.check f = true) (h : ¬ Separated c) :
    ∃ r, inspect f (init c) = some r ∧
      r.final = .aborted 2 (if c.base = c.quote then 1 else 2) ∧
      (effects r).log = [] ∧ writes f c = none := by
  rw [actual ok,writes,decoded ok]
  refine ⟨_,rfl,?_⟩
  simp only [select,init,CodeSeedGuards.init,decide_eq_true_eq]
  repeat' split
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | (exfalso; apply h; unfold Separated; solve_by_elim (maxDepth := 14) [And.intro])

theorem fresh (ok : CodeC10SeedProgram.check f = true) (c : Config n) (prior : Option (Store n)) :
    deploy f c prior = if prior.isNone ∧ Separated c then some (initial c) else none := by
  cases prior with
  | some _ => simp [deploy]
  | none =>
    by_cases h : Separated c
    · obtain ⟨_,_,_,_,yes⟩ := ordered ok h
      simp [deploy,yes,h,roundtrip]
    · obtain ⟨_,_,_,_,no⟩ := rejected ok h
      simp [deploy,no,h]

variable {α : Type}

def execute (file : File) (s : Store n) (h : Host n α) (q : Request α) :=
  (inspect file (input s h q)).bind (attach (inspect file (gate s h.actor)))

theorem frames (ok : CodeC10SeedProgram.check f = true) (s : Store n) (h : Host n α) (q : Request α) :
    execute f s h q =
      attach (some (spec (.ownerCheck (decide (h.actor = s.config.owner)))))
        (spec (select (input s h q))) := by
  rw [execute,actual ok,actual ok]
  rfl

theorem refused (ok : CodeC10SeedProgram.check f = true) (s : Store n) (h : Host n α)
    (other : h.actor ≠ s.config.owner) (p : α) (b : Bool) :
    let r := spec (.ownerCheck false)
    execute f s h (.permission p b) =
      some ⟨.aborted 2 3,.call 826 .ownerCheck [] :: r.log⟩ ∧
    execute f s h (.pause 0) =
      some ⟨.aborted 2 3,[.test 918 0x1010a .paused (.lit 17),
        .test 931 0x1010a .paused (.lit 15),.call 1004 .ownerCheck []] ++ r.log⟩ := by
  dsimp only
  rw [frames ok,frames ok,decide_eq_false other]
  constructor
  · simp only [select,input]
    split
    · cases decide (h.name p = some "CanTransferAsset") <;> rfl
    · rfl
  · rfl

/-- The JSON is already visible to the host before the name check.
After an owner check succeeds the caller discloses this same prefix
even for missing and disallowed names. -/
theorem disclosed (ok : CodeC10SeedProgram.check f = true) (s : Store n) (h : Host n α)
    (own : h.actor = s.config.owner) (p : α) (b : Bool) :
    ∃ stop tail, execute f s h (.permission p b) =
      some ⟨stop,[.call 826 .ownerCheck []] ++ (spec (.ownerCheck true)).log ++
        [.publish .json,.publish (.lit 31),.readName .json (.lit 31)] ++ tail⟩ := by
  rw [frames ok,decide_eq_true own]
  simp only [select,input]
  split
  · cases decide (h.name p = some "CanTransferAsset") <;> exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩

def run (file : File) (s : Store n) (h : Host n α) (q : Request α) : Option (Outcome n α) :=
  if h.admin then (execute file s h q).bind (interpret s h q)
  else some .denied

theorem exactCall (ok : CodeC10SeedProgram.check f = true) (s : Store n) (h : Host n α) (q : Request α) :
    run f s h q = some (expected s h q) := by
  rw [run,frames ok,expected.eq_def]
  split
  · cases q with
    | pause z =>
      simp only [select,input,CodeSeedGuards.pause,decide_eq_true_eq,Bool.not_eq_true',
        decide_eq_false_iff_not]
      by_cases zero : z = 0
      · subst z
        by_cases own : h.actor = s.config.owner <;> simp only [own,decide_true,decide_false,
          ite_true,ite_false] <;> rfl
      by_cases one : z = 1
      · subst z
        by_cases own : h.actor = s.config.owner
        · simp only [zero,own,decide_true,ite_true,ite_false,true_or]; rfl
        simp only [zero,own,decide_false,ite_false,false_or]
        by_cases g : h.actor = s.config.guardian <;> simp only [g,ite_true,ite_false] <;> rfl
      simp only [zero,one,not_false_eq_true,ite_true,ite_false]
      rfl
    | permission p b =>
      simp only [select,input]
      by_cases own : h.actor = s.config.owner
      · simp only [own,ne_eq,not_true_eq_false,ite_false,decide_true]
        cases field : h.name p with
        | none => rfl
        | some k =>
          by_cases good : k = "CanTransferAsset" <;> cases b <;>
            simp only [Option.isSome_some,ite_true,Option.some.injEq,good,decide_true,
              decide_false,not_false_eq_true,not_true_eq_false,ite_false] <;> rfl
      · simp only [own]
        split
        · cases decide (h.name p = some "CanTransferAsset") <;> rfl
        · rfl
  · rfl

theorem pause_iff (ok : CodeC10SeedProgram.check f = true) (s : Store n) (h : Host n α)
    (z : Int) (b : Bool) :
    run f s h (.pause z) = some (.set b) ↔ CanSet s h z ∧ b = decide (z = 1) := by
  rw [exactCall ok]
  by_cases one : z = 1 <;> simp only [expected,CanSet,Option.some.injEq,one,decide_true,decide_false]
  all_goals grind

theorem change_iff (ok : CodeC10SeedProgram.check f = true) (s : Store n) (h : Host n α)
    (p body : α) (b enabled : Bool) (who : Fin n) (pool : List UInt8) :
    run f s h (.permission p b) = some (.change pool who body enabled) ↔
      CanChange s h p who ∧ pool = s.config.pool ∧ body = p ∧ enabled = b := by
  rw [exactCall ok]
  simp only [expected,CanChange,proposal,Option.some.injEq]
  repeat' split
  all_goals grind

variable [DecidableEq α]

/-- Atomic commit is external. Permission storage is indexed by both
recipient and complete payload. In particular, the name guard alone does
not establish that a permission bucket belongs to the executor. -/
def commit (file : File) (a : Book n α) (r : Call n α) : Book n α :=
  if r.accepted then
    match run file a.store r.host r.request with
    | some (.set b) => {a with store := {a.store with paused := b}}
    | some (.change _ who p b) =>
      {a with granted := fun i v => if i = who ∧ v = p then b else a.granted i v}
    | _ => a
  else a

theorem pause (ok : CodeC10SeedProgram.check f = true) (a : Book n α) (h : Host n α) (z : Int)
    (accepted : Bool) :
    commit f a ⟨h,.pause z,accepted⟩ =
      if accepted = true ∧ CanSet a.store h z then
        {a with store := {a.store with paused := decide (z = 1)}} else a := by
  have ran := exactCall ok a.store h (.pause z)
  simp only [expected] at ran
  repeat' split at ran
  all_goals simp only [commit,ran,CanSet]
  all_goals by_cases one : z = 1 <;> simp only [one,decide_true,decide_false] <;> grind

theorem permission (ok : CodeC10SeedProgram.check f = true) (a : Book n α) (h : Host n α)
    (p : α) (b accepted : Bool) :
    let u := commit f a ⟨h,.permission p b,accepted⟩
    u.store = a.store ∧ ∀ who v, u.granted who v =
      if accepted = true ∧ CanChange a.store h p who ∧ v = p then b else a.granted who v := by
  have ran := exactCall ok a.store h (.permission p b)
  simp only [expected,proposal] at ran
  repeat' split at ran
  all_goals cases accepted <;> simp only [commit,ran,CanChange,Bool.false_eq_true,ite_false,ite_true]
  all_goals refine ⟨trivial,fun who v => ?_⟩
  all_goals grind

theorem immutable (file : File) (a : Book n α) (rs : List (Call n α)) :
    let s := (rs.foldl (commit file) a).store
    s.config = a.store.config ∧ s.initialized = a.store.initialized ∧
      s.totals = a.store.totals ∧ s.slot = a.store.slot := by
  induction rs generalizing a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    rw [List.foldl_cons]
    have step := ih (commit file a r)
    unfold commit at step ⊢
    split at step <;> try split at step
    all_goals simp_all

theorem locked (ok : CodeC10SeedProgram.check f = true) (a : Book n α) (rs : List (Call n α))
    (initially : a.store.paused = true)
    (noResume : ∀ r ∈ rs, r.request = .pause 0 → r.accepted = true →
      r.host.admin = true → r.host.actor ≠ a.store.config.owner) :
    (rs.foldl (commit f) a).store.paused = true := by
  induction rs generalizing a with
  | nil => exact initially
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    · obtain ⟨h,q,accepted⟩ := r
      cases q with
      | permission p b => rw [(permission ok a h p b accepted).1,initially]
      | pause z =>
        rw [pause ok]
        split
        · rename_i acceptedCall
          rcases acceptedCall.2.2 with ⟨rfl,own⟩ | ⟨rfl,_⟩
          · exact (noResume _ List.mem_cons_self rfl acceptedCall.1 acceptedCall.2.1 own).elim
          · rfl
        · exact initially
    · have fixed := (immutable f a [r]).1
      rw [List.foldl_cons,List.foldl_nil] at fixed
      rw [fixed]
      exact fun y hy => noResume y (List.mem_cons_of_mem _ hy)

theorem protectedRight (ok : CodeC10SeedProgram.check f = true) (a : Book n α) (rs : List (Call n α))
    (who : Fin n) (v : α)
    (unchanged : ∀ r ∈ rs, ∀ b, r.request = .permission v b → r.accepted = true →
      ¬ CanChange a.store r.host v who) :
    (rs.foldl (commit f) a).granted who v = a.granted who v := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    · obtain ⟨h,q,accepted⟩ := r
      cases q with
      | pause z => rw [pause ok]; split <;> rfl
      | permission p b =>
        rw [(permission ok a h p b accepted).2]
        split
        · rename_i yes
          obtain ⟨good,valid,rfl⟩ := yes
          exact (unchanged _ List.mem_cons_self b rfl good valid).elim
        · rfl
    · have fixed := (immutable f a [r]).1
      rw [List.foldl_cons,List.foldl_nil] at fixed
      unfold CanChange
      rw [fixed]
      exact fun y hy => unchanged y (List.mem_cons_of_mem _ hy)

end SoraSwap.CodeC10SeedAdmin

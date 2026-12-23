/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Selection
import SoraSwap.CodeC10Policy
import SoraSwap.CodeC10TargetFlow

/-!
A C10 helper captures its argument table from incoming r10. An incoming-edge
check excludes entries halfway through the loads, including saved return
addresses. Side paths can rejoin the helper only after passing the same
loads. Between capture and selection, each decoded destination may take
an arbitrary value. The conclusion concerns register contents only.
-/
namespace SoraSwap.CodeC10Carry
open CodeC10Policy (Loaded)
open CodeC10Image (text)
open CodeFlow (Text State fetch edges)
open CodeC10Control (instruction)
open CodePassage (previous)
open CodeC10TargetFlow (History)
open CodeSelection (Algebra initial)
open CodeC10Selection (run)

abbrev Slots := List (Nat × Nat)

def loaded (n : Nat) : Slots := [(24,0),(23,1),(9,2),(8,3)].take n
def words (n : Nat) :=
  [0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x3046c018].take (n+1)

def front (c n : Nat) := (previous (c + (n+1)) (n+1)).reverse

/-- Consecutive loads through r27, which holds the original r10 pointer. -/
def Captured (x : Loaded) (c n : Nat) :=
  ∀ (α : Type) (a : Algebra α), ∃ b,
    run x.file a (initial a) (front c n) = some b ∧
      ∀ p ∈ loaded n, b p.1 = a.load (a.reg 10) (8*p.2)

variable {x : Loaded} {c stop n : Nat} {keep : Slots}

theorem captured (slots : n = 3 ∨ n = 4)
    (raw : (front c n).map (fetch (text x.file)) = words n) : Captured x c n := by
  intro α a
  rcases slots with rfl | rfl
  · have pcs : front c 3 = [c,c+1,c+2,c+3] := by rfl
    rw [pcs] at raw ⊢
    change List.map _ _ = [0x20da8000,0x30c6c000,0x30bec008,0x304ec010] at raw
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at raw
    obtain ⟨h0,h1,h2,h3,_⟩ := raw
    simp only [run,CodeC10Selection.action,h0,h1,h2,h3]
    refine ⟨_,rfl,?_⟩
    intro p mem
    change p ∈ [(24,0),(23,1),(9,2)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  · have pcs : front c 4 = [c,c+1,c+2,c+3,c+4] := by rfl
    rw [pcs] at raw ⊢
    change List.map _ _ = [0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x3046c018] at raw
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at raw
    obtain ⟨h0,h1,h2,h3,h4,_⟩ := raw
    simp only [run,CodeC10Selection.action,h0,h1,h2,h3,h4]
    refine ⟨_,rfl,?_⟩
    intro p mem
    change p ∈ [(24,0),(23,1),(9,2),(8,3)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rfl

/-- The recognized arithmetic, pointer, integer and load instructions
    write their destination. A store or local branch writes no register.
    For the listed host services, conservatively allow all r10 through
    r15 to change. An unrecognized word may change any register. -/
def writes (w r : Nat) : Bool :=
  match CodeC10Word.decode w with
  | some (.three op d _ _) => if op = 0x0e ∨ op = 0x0f then d == r else true
  | some (.immediate op d _ _) => if [0x20,0x23,0x30].contains op then d == r else true
  | some (.literal _ d _) => d == r
  | some (.store ..) | some (.branch ..) | some (.jal 0 _) | some (.jump false _) => false
  | some (.syscall id) =>
    if [0x50,0x56,0x5f,0xe0,0xf0,0x10035,0x10036,0x1010e,0x1010f,0x10140,0x1014e].contains id
    then 10 ≤ r && r ≤ 15 else true
  | _ => true

def safe (t : Text) (keep : Slots) (i : Nat) :=
  keep.all fun p => !writes (fetch t i) p.1

/-- History lists are newest first. Each possible write is unconstrained
    and may depend on the step number, PC, prior register bank and index. -/
abbrev Changes (α : Type) := Nat → Nat → (Nat → α) → Nat → α

def replay {α : Type} (t : Text) (change : Changes α) (r : Nat → α) :
    List Nat → Nat → α
  | [], j => r j
  | i :: tail, j =>
    let prior := replay t change r tail
    if writes (fetch t i) j then change tail.length i prior j else prior j

theorem retained {α : Type} {t : Text} {xs : List Nat} (change : Changes α)
    (r : Nat → α) (good : ∀ i ∈ xs, safe t keep i = true) {p : Nat × Nat} (mem : p ∈ keep) :
    replay t change r xs p.1 = r p.1 := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    have miss : (!writes (fetch t i) p.1) = true := List.all_eq_true.mp (good i List.mem_cons_self) p mem
    simp at miss
    simp only [replay,miss,Bool.false_eq_true,↓reduceIte]
    exact ih (fun j h => good j (List.mem_cons_of_mem _ h))

structure Region where
  capture : Nat
  stop : Nat
  slots : Nat
  keep : Slots
  cold : List (Nat × Nat)

def Region.first (g : Region) := g.capture + (g.slots + 1)

/-- Interior positions include selection itself and optional inclusive
    intervals for out-of-line paths. The initial copy is excluded. -/
def inside (g : Region) (i : Nat) : Bool :=
  g.capture < i && (i ≤ g.stop || g.cold.any fun r => r.1 ≤ i && i ≤ r.2)

def ordinary : CodeFlow.Inst → Bool
  | .call _ => false
  | _ => true

def enters (t : Text) (g : Region) (i j : Nat) : Bool :=
  if j ≤ g.first then j == i+1
  else g.first ≤ i && inside g i && safe t g.keep i

def checkAt (t : Text) (g : Region) (i : Nat) :=
  let op := instruction t i
  (edges i op).all fun j => !inside g j || (ordinary op && enters t g i j)

def scan (t : Text) (g : Region) : Nat → Nat → Bool
  | 0, i => i >= t.size || checkAt t g i
  | depth+1, i => scan t g depth i && scan t g depth (i + (1 <<< depth))

def check (x : Loaded) (capture stop slots : Nat) (keep : Slots)
    (cold : List (Nat × Nat) := []) :=
  let t := text x.file
  let g : Region := ⟨capture,stop,slots,keep,cold⟩
  let depth := t.size.log2 + 1
  (slots == 3 || slots == 4) && g.first ≤ stop && stop < t.size &&
    !keep.isEmpty && keep.all (loaded slots).contains &&
    (front capture slots).map (fetch t) == words slots &&
    (x.directory.all fun r => !inside g (r.address / 4)) &&
    t.size ≤ (1 <<< depth) && scan t g depth 0

variable {g : Region} {t : Text} {i j start depth lo : Nat}

theorem covered (h : scan t g depth lo = true) (lower : lo ≤ i)
    (upper : i < lo + (1 <<< depth)) (live : i < t.size) : checkAt t g i = true := by
  induction depth generalizing lo with
  | zero =>
    have eq : lo = i := by simp only [Nat.shiftLeft_zero] at upper; omega
    subst lo
    simpa [scan,Nat.not_le.mpr live] using h
  | succ d ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at upper
    by_cases side : i < lo + (1 <<< d)
    · exact ih h.1 lower side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

def Checked (t : Text) (g : Region) := ∀ i, i < t.size → checkAt t g i = true

theorem edge (h : Checked t g) (live : i < t.size) (go : j ∈ edges i (instruction t i))
    (insideJ : inside g j = true) :
    ordinary (instruction t i) = true ∧ enters t g i j = true := by
  have ok := List.all_eq_true.mp (h i live) j go
  simpa only [insideJ,Bool.not_true,Bool.false_or,Bool.and_eq_true] using ok

/-- A history reaching the capture frontier can be cut at the beginning
    of the prologue. All newer PCs preserve the retained registers. -/
def Cut (t : Text) (start c n : Nat) (keep : Slots) (xs : List Nat) :=
  ∃ prior stack tail, History t start ⟨c,stack⟩ prior ∧
    xs = tail ++ (previous (c + (n+1)) (n+1) ++ prior) ∧
    ∀ i ∈ tail, safe t keep i = true

def Arrived (t : Text) (g : Region) (start i : Nat) (xs : List Nat) :=
  if i ≤ g.first then
    ∃ prior stack, History t start ⟨g.capture,stack⟩ prior ∧
      xs = previous i (i-g.capture) ++ prior
  else Cut t start g.capture g.slots g.keep xs

variable {xs : List Nat} {s : State}

theorem past (h : Arrived t g start i xs) (atLeast : g.first ≤ i) :
    Cut t start g.capture g.slots g.keep xs := by
  unfold Arrived at h
  split at h
  · have eq : i = g.first := by omega
    subst i
    obtain ⟨prior,stack,hist,eq⟩ := h
    rw [Region.first,Nat.add_sub_cancel_left] at eq
    exact ⟨prior,stack,[],hist,eq,by simp⟩
  · exact h

theorem advance {saved : List Nat} (room : g.first ≤ g.stop)
    (before : History t start ⟨i,saved⟩ xs)
    (ind : inside g i = true → Arrived t g start i xs)
    (live : inside g j = true) (ok : enters t g i j = true) :
    Arrived t g start j (i :: xs) := by
  unfold enters at ok
  unfold Arrived
  split
  · rename_i early
    rw [ite_eq_left early,beq_iff_eq] at ok
    subst j
    have begins : g.capture ≤ i := by
      rw [inside,Bool.and_eq_true,decide_eq_true_eq] at live
      exact Nat.le_of_lt_succ live.1
    rw [show i+1-g.capture = i-g.capture+1 by omega,previous]
    by_cases first : i = g.capture
    · subst i
      exact ⟨xs,saved,before,by simp [previous]⟩
    · have mid : inside g i = true := by
        simp [inside,show g.capture < i by omega,show i ≤ g.stop by omega]
      have prior := ind mid
      rw [Arrived,ite_eq_left (show i ≤ g.first by omega)] at prior
      obtain ⟨pre,stack,hist,eq⟩ := prior
      exact ⟨pre,stack,hist,by rw [eq]; rfl⟩
  · rename_i later
    rw [ite_eq_right later,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pre,stack,tail,hist,eq,good⟩ := past (ind ok.1.2) ok.1.1
    refine ⟨pre,stack,i::tail,hist,by rw [eq]; rfl,?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | more
    · exact ok.2
    · exact good _ more

theorem history (checked : Checked t g) (room : g.first ≤ g.stop)
    (outside : inside g start = false)
    (live : ∀ state, CodeC10Flow.Run t start state → state.pc < t.size)
    (h : History t start s xs) :
    (inside g s.pc = true → Arrived t g start s.pc xs) ∧
      ∀ j ∈ s.stack, inside g j = false := by
  induction h with
  | initial => simp [outside]
  | @more a b prior before go ih =>
    have valid := live _ (CodeC10TargetFlow.run before)
    cases go with
    | @ordinary i j st _ step =>
      exact ⟨fun hit => advance room before ih.1 hit (edge checked valid step hit).2,ih.2⟩
    | @enter i dest st call =>
      have clear : ∀ j ∈ [dest,i+1], inside g j = false := by
        intro j mem
        cases h : inside g j with
        | false => rfl
        | true =>
          have bad := (edge checked valid (j := j) (by simpa [call,edges] using mem) h).1
          simp [call,ordinary] at bad
      refine ⟨?_,?_⟩
      · simp [clear dest List.mem_cons_self]
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact clear _ (by simp)
        · exact ih.2 _ tail
    | @leave i j st _ =>
      refine ⟨?_,fun _ mem => ih.2 _ (List.mem_cons_of_mem _ mem)⟩
      simp [ih.2 j List.mem_cons_self]

/-- For every opening bank and argument-table load interpretation, the
    helper loads every slot. At selection the retained slots still have
    those same values regardless of all intervening register results. -/
def Carried (x : Loaded) (start c n : Nat) (keep : Slots) (xs : List Nat) :=
  ∃ prior stack tail, History (text x.file) start ⟨c,stack⟩ prior ∧
    xs = tail ++ (previous (c + (n+1)) (n+1) ++ prior) ∧
    (∀ i ∈ tail, safe (text x.file) keep i = true) ∧
    ∀ (α : Type) (a : Algebra α), ∃ b,
      run x.file a (initial a) (front c n) = some b ∧
      (∀ p ∈ loaded n, b p.1 = a.load (a.reg 10) (8*p.2)) ∧
      ∀ (change : Changes α) (p : Nat × Nat), p ∈ keep →
        replay (text x.file) change b tail p.1 = a.load (a.reg 10) (8*p.2)

theorem carried (copy : Captured x c n) (subset : keep ⊆ loaded n)
    (cut : Cut (text x.file) start c n keep xs) : Carried x start c n keep xs := by
  obtain ⟨prior,stack,tail,history,eq,good⟩ := cut
  refine ⟨prior,stack,tail,history,eq,good,?_⟩
  intro α a
  obtain ⟨b,executed,values⟩ := copy α a
  exact ⟨b,executed,values,fun change p mem =>
    (retained change b good mem).trans (values p (subset mem))⟩

structure Verified (x : Loaded) (capture stop slots : Nat) (keep : Slots) : Prop where
  count : slots = 3 ∨ slots = 4
  bounds : capture + (slots+1) ≤ stop ∧ stop < (text x.file).size
  nonempty : keep ≠ []
  subset : keep ⊆ loaded slots
  raw : (front capture slots).map (fetch (text x.file)) = words slots
  copy : Captured x capture slots
  trace : ∀ r ∈ x.directory, ∀ stack xs,
    History (text x.file) (r.address / 4) ⟨stop,stack⟩ xs →
      Carried x (r.address / 4) capture slots keep xs

theorem verified {cold : List (Nat × Nat)} (h : check x c stop n keep cold = true) :
    Verified x c stop n keep := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨slots,room⟩,live⟩,nonempty⟩,valid⟩,raw⟩,roots⟩,size⟩,scanOK⟩ := h
  simp at nonempty roots
  let g : Region := ⟨c,stop,n,keep,cold⟩
  have checked : Checked (text x.file) g :=
    fun i hi => covered scanOK (Nat.zero_le i) (by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hi size) hi
  have subset : keep ⊆ loaded n := fun _ mem => valid _ mem
  have copy := captured slots raw
  refine ⟨slots,⟨room,live⟩,nonempty,subset,raw,copy,?_⟩
  intro r mem stack xs steps
  have insideStop : inside g stop = true := by
    change c + (n+1) ≤ stop at room
    simp [inside,g,show c < stop by omega]
  have coveredRun := history checked room (roots r mem)
    (fun state runS => ((x.proof.all r mem).execution state runS).1) steps
  exact carried copy subset (past (coveredRun.1 insideStop) room)

end SoraSwap.CodeC10Carry

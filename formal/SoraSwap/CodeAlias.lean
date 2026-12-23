/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCarry

/-!
A successful GET_AUTHORITY followed by a move establishes the user or
trader alias. Track it over ordinary instructions and a stack of saved
continuations. Private calls can change the register. For four specific
N3x call sites the return proof assumes the caller's word is restored.
The router conclusion has no private-return premise.
-/
namespace SoraSwap.CodeAlias
open CodeImage (text)
open CodePolicy (Loaded)
open CodeFlow (Text State fetch instruction edges)
open CodePassage (History)

structure Group where
  capture : Nat
  alias : Nat
  stops : List Nat
  calls : List (Nat × Nat)
  router : Bool

/-- The private return obligation names both the call site and its
    decoded destination. No other return is assumed to preserve a word. -/
def group (x : Loaded) (c r : Nat) (stops : List Nat) : Group :=
  let calls := if x.file.owner = "n3x.n3x_hub" then
    if c = 200 ∧ r = 23 then [(211,63),(222,2821)]
    else if c = 829 ∧ r = 8 then [(840,63),(852,2038)]
    else []
  else []
  ⟨c,r,stops,calls,x.file.owner == "dlmm.dlmm_router"⟩

def Group.copy (g : Group) := 0x20000a00 + 65536*g.alias

/-- Incoming edges and roots are checked against this candidate region,
    including both sides of the out-of-line router branch. -/
def inside (g : Group) (j : Nat) :=
  g.capture < j && g.stops.any (j ≤ ·) && !(g.router && 1601 < j && j < 1651)

/-- Extend the helper destination model to ADD, JAL, RET and the host calls
    used between transfers. The host result range is r10 through r15. -/
def writes (w r : Nat) : Bool :=
  if w == 0x48000100 then false
  else if w >>> 16 == 0x4601 then r == 1
  else if w >>> 24 == 1 then (w >>> 16) % 256 == r
  else if [0x60000023,0x6000002c,0x600000a4,0x600000a9,0x6201010a,
           0x62010143,0x62010144].contains w then 10 ≤ r && r ≤ 15
  else CodeCarry.writes w r

def boundary (g : Group) (i : Nat) := inside g i && i != g.capture + 1

def ordinary (t : Text) (g : Group) (i j : Nat) :=
  if j = g.capture + 1 then i == g.capture
  else if i = g.capture + 1 then inside g i
  else boundary g i && !writes (fetch t i) g.alias

def edgeOK (t : Text) (g : Group) (i : Nat) :=
  match instruction t i with
  | .call d =>
    !inside g d && (!inside g (i+1) ||
      (boundary g i && boundary g (i+1) && g.calls.contains (i,d)))
  | op => (edges i op).all fun j => !inside g j || ordinary t g i j

def scan (t : Text) (g : Group) : Nat → Nat → Bool
  | 0, i => i ≥ t.size || edgeOK t g i
  | d+1, i => scan t g d i && scan t g d (i + (1 <<< d))

def check (x : Loaded) (capture alias : Nat) (stops : List Nat) : Bool :=
  let t := text x.file
  let g := group x capture alias stops
  let d := t.size.log2 + 1
  (alias == 8 || alias == 23) && !stops.isEmpty &&
    (stops.all fun j => j < t.size && boundary g j) &&
    fetch t capture == 0x600000a4 && fetch t (capture+1) == g.copy &&
    (x.directory.all fun r => !inside g (r.address / 4)) &&
    t.size ≤ (1 <<< d) && scan t g d 0

variable {t : Text} {g : Group} {i j depth lo start : Nat}

theorem covered (h : scan t g depth lo = true) (lower : lo ≤ i)
    (upper : i < lo + (1 <<< depth)) (live : i < t.size) : edgeOK t g i = true := by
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

structure Checked (t : Text) (g : Group) : Prop where
  reg : g.alias = 8 ∨ g.alias = 23
  auth : fetch t g.capture = 0x600000a4
  copy : fetch t (g.capture+1) = g.copy
  edges : ∀ i, i < t.size → edgeOK t g i = true

variable {α : Type}

/-- All initial registers and every otherwise unmodeled destination
    value may vary. The authority is the value produced by the host. -/
structure Machine (α : Type) where
  reg : Nat → α
  authority : α
  change : CodeCarry.Changes α

def update (m : Machine α) (n i w : Nat) (r : Nat → α) (j : Nat) : α :=
  if writes w j then
    if w = 0x600000a4 ∧ j = 10 then m.authority
    else if w >>> 24 = 0x20 ∧ w % 256 = 0 then r ((w >>> 8) % 256)
    else m.change n i r j
  else r j

def bank (t : Text) (m : Machine α) : List Nat → Nat → α
  | [] => m.reg
  | i :: xs => update m xs.length i (fetch t i) (bank t m xs)

structure Saved (α : Type) where
  site : Nat
  target : Nat
  word : α
  deriving DecidableEq

def saved (t : Text) (g : Group) (m : Machine α) : List Nat → List (Saved α)
  | [] => []
  | i :: xs =>
    match instruction t i with
    | .call dst => ⟨i,dst,bank t m xs g.alias⟩ :: saved t g m xs
    | .ret => (saved t g m xs).tail
    | _ => saved t g m xs

/-- Restrict the assumption to a return from a named private call.
    The actual register must already hold the saved value before RET.
    No value is restored by the semantics of RET itself. -/
def Restored (t : Text) (g : Group) (m : Machine α) : List Nat → Prop
  | [] => True
  | i :: xs => Restored t g m xs ∧
    (instruction t i = .ret → ∀ f rest, saved t g m xs = f :: rest →
      (f.site,f.target) ∈ g.calls → bank t m xs g.alias = f.word)

def Seen (g : Group) (xs : List Nat) :=
  ∃ tail prior, xs = tail ++ ((g.capture+1) :: g.capture :: prior)

variable {m : Machine α} {s : State} {xs : List Nat}

theorem Seen.more (i : Nat) (h : Seen g xs) : Seen g (i :: xs) := by
  obtain ⟨tail,prior,rfl⟩ := h
  exact ⟨i::tail,prior,rfl⟩

def Current (t : Text) (g : Group) (m : Machine α) (i : Nat) (xs : List Nat) :=
  inside g i = true →
    if i = g.capture+1 then (∃ prior, xs = g.capture :: prior) ∧ bank t m xs 10 = m.authority
    else Seen g xs ∧ bank t m xs g.alias = m.authority

def Pending (g : Group) (m : Machine α) (xs : List Nat) (f : Saved α) :=
  inside g (f.site+1) = true →
    f.site+1 ≠ g.capture+1 ∧ (f.site,f.target) ∈ g.calls ∧ Seen g xs ∧ f.word = m.authority

structure Valid (t : Text) (g : Group) (m : Machine α) (s : State) (xs : List Nat) : Prop where
  current : Current t g m s.pc xs
  stack : (saved t g m xs).map (fun f => f.site + 1) = s.stack
  resumes : ∀ f ∈ saved t g m xs, Pending g m xs f

theorem Pending.more {f : Saved α} (i : Nat) (h : Pending g m xs f) :
    Pending g m (i :: xs) f := by
  intro mem
  obtain ⟨a,b,c,d⟩ := h mem
  exact ⟨a,b,c.more i,d⟩

theorem value (h : Current t g m i xs) (key : boundary g i = true) :
    Seen g xs ∧ bank t m xs g.alias = m.authority := by
  simp only [boundary,Bool.and_eq_true,bne_iff_ne] at key
  simpa only [ite_eq_right key.2] using h key.1

theorem localStep (ok : Checked t g) (h : Current t g m i xs)
    (move : ordinary t g i j = true) : Current t g m j (i :: xs) := by
  intro _
  unfold ordinary at move
  split
  · rename_i first
    rw [ite_eq_left first,beq_iff_eq] at move
    subst i
    refine ⟨⟨xs,rfl⟩,?_⟩
    rw [bank,ok.auth]
    rfl
  · rename_i later
    rw [ite_eq_right later] at move
    split at move
    · rename_i atCopy
      subst i
      have prev := h move
      rw [ite_eq_left rfl] at prev
      obtain ⟨⟨prior,eq⟩,temp⟩ := prev
      refine ⟨⟨[],prior,by rw [eq]; rfl⟩,?_⟩
      rw [bank,ok.copy,← temp,Group.copy]
      rcases ok.reg with reg | reg <;> rw [reg] <;> rfl
    · simp at move
      obtain ⟨seen,word⟩ := value h move.1
      exact ⟨seen.more i,by simp [bank,update,move.2,word]⟩

theorem returned {w : Nat} (h : CodeFlow.decode i w = .ret) : w = 0x48000100 := by
  simp only [CodeFlow.decode,CodeFlow.relative] at h
  repeat' first | split at h | contradiction
  all_goals simp_all

theorem history (ok : Checked t g) (outside : inside g start = false)
    (live : ∀ q, CodeFlow.Run t start q → q.pc < t.size) (h : History t start s xs)
    (returns : Restored t g m xs) : Valid t g m s xs := by
  induction h with
  | initial => exact ⟨by simp [Current,outside],rfl,by simp [saved]⟩
  | @more a b prior before step ih =>
    rw [Restored] at returns
    have known := ih returns.1
    have localOK := ok.edges a.pc (live _ (CodePassage.run before))
    cases step with
    | @ordinary i j stack notCall hit =>
      have notRet : instruction t i ≠ .ret := by intro eq; simp [eq,edges] at hit
      have same : saved t g m (i :: prior) = saved t g m prior := by
        rw [saved]
        cases inst : instruction t i <;> first | rfl | exact False.elim (notRet inst) |
          exact False.elim (notCall _ inst)
      refine ⟨?_,by rw [same]; exact known.stack,?_⟩
      · intro valid
        change edgeOK t g i = true at localOK
        have row : (edges i (instruction t i)).all (fun j =>
            !inside g j || ordinary t g i j) = true := by
          unfold edgeOK at localOK
          cases inst : instruction t i <;> first | exact False.elim (notCall _ inst) |
            simpa only [inst] using localOK
        have move := List.all_eq_true.mp row j hit
        change inside g j = true at valid
        exact localStep ok known.current (j := j) (by simpa [valid] using move) valid
      · rw [same]
        exact fun f mem => (known.resumes f mem).more i
    | @enter i dest stack call =>
      have same : saved t g m (i::prior) = ⟨i,dest,bank t m prior g.alias⟩ :: saved t g m prior := by
        rw [saved,call]
      change edgeOK t g i = true at localOK
      simp [edgeOK,call] at localOK
      refine ⟨by simp [Current,localOK.1],?_,?_⟩
      · rw [same,List.map_cons,known.stack]
      · rw [same]
        intro f mem
        rcases List.mem_cons.mp mem with rfl | tail
        · intro valid
          change inside g (i+1) = true at valid
          have resume := localOK.2.resolve_left (by simp [valid])
          obtain ⟨seen,word⟩ := value known.current resume.1.1
          have atEnd := resume.1.2
          simp [boundary] at atEnd
          exact ⟨Nat.succ_ne_succ_iff.mpr atEnd.2,resume.2,seen.more i,word⟩
        · exact (known.resumes f tail).more i
    | @leave i j stack ret =>
      have eq : (saved t g m prior).map (fun f => f.site + 1) = j :: stack := known.stack
      cases back : saved t g m prior with
      | nil => simp [back] at eq
      | cons f rest =>
        rw [back,List.map_cons,List.cons.injEq] at eq
        obtain ⟨rfl,eq⟩ := eq
        have same : saved t g m (i::prior) = rest := by rw [saved,ret,back]; rfl
        refine ⟨?_,by rw [same]; exact eq,?_⟩
        · intro insideJ
          obtain ⟨notFirst,site,seen,word⟩ :=
            known.resumes f (by rw [back]; exact List.mem_cons_self) insideJ
          have restored := returns.2 ret f rest back site
          have keep : writes (fetch t i) g.alias = false := by
            rw [returned ret]; rfl
          rw [ite_eq_right notFirst]
          exact ⟨seen.more i,by simp only [bank,update,keep,Bool.false_eq_true,↓reduceIte,restored,word]⟩
        · rw [same]
          exact fun v mem => (known.resumes v (by rw [back]; exact List.mem_cons_of_mem _ mem)).more i

theorem noCalls (empty : g.calls = []) : Restored t g m xs := by
  induction xs with
  | nil => trivial
  | cons i prior ih =>
    exact ⟨ih,fun _ _ _ _ mem => False.elim (by simp [empty] at mem)⟩

/-- Presence of the authority and copy instructions in the history
    requires no assumptions about actual register values. -/
theorem observed (ok : Checked t g) (outside : inside g start = false)
    (live : ∀ q, CodeFlow.Run t start q → q.pc < t.size) (h : History t start s xs)
    (stop : boundary g s.pc = true) : Seen g xs := by
  let unit : Machine Unit := ⟨fun _ => (),(),fun _ _ _ _ => ()⟩
  have restores (ys : List Nat) : Restored t g unit ys := by
    induction ys with
    | nil => trivial
    | cons _ _ ih => exact ⟨ih,fun _ _ _ _ _ => Subsingleton.elim ..⟩
  exact (value (history ok outside live h (restores xs)).current stop).1

structure Verified (x : Loaded) (capture alias : Nat) (stops : List Nat) : Prop where
  register : alias = 8 ∨ alias = 23
  authority : fetch (text x.file) capture = 0x600000a4
  copy : fetch (text x.file) (capture+1) = 0x20000a00 + 65536*alias
  nonempty : stops ≠ []
  bounded : ∀ j ∈ stops, j < (text x.file).size
  trace : ∀ r ∈ x.directory, ∀ j ∈ stops, ∀ stack xs,
    History (text x.file) (r.address / 4) ⟨j,stack⟩ xs →
    let g := group x capture alias stops
    Seen g xs ∧
      (∀ (α : Type) (m : Machine α), Restored (text x.file) g m xs →
        bank (text x.file) m xs alias = m.authority) ∧
      (g.calls = [] → ∀ (α : Type) (m : Machine α), bank (text x.file) m xs alias = m.authority)

theorem verified {x : Loaded} {capture alias : Nat} {stops : List Nat}
    (h : check x capture alias stops = true) : Verified x capture alias stops := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨reg,nonempty⟩,ends⟩,auth⟩,copy⟩,roots⟩,size⟩,scanOK⟩ := h
  simp at roots nonempty
  let g := group x capture alias stops
  have ok : Checked (text x.file) g := ⟨reg,auth,copy,fun i live =>
    covered scanOK (Nat.zero_le i) (by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le live size) live⟩
  refine ⟨reg,auth,copy,nonempty,fun i mem => (ends i mem).1,?_⟩
  intro r mem j stop stack prior steps
  have live := fun state run => ((x.proof.all r mem).2.2.2.2 state run).1
  have hit : boundary g j = true := (ends j stop).2
  have result (α : Type) (m : Machine α) (restore : Restored (text x.file) g m prior) :=
    (value (history ok (roots r mem) live steps restore).current hit).2
  exact ⟨observed ok (roots r mem) live steps hit,result,
    fun empty _ m => result _ m (noCalls empty)⟩

end SoraSwap.CodeAlias

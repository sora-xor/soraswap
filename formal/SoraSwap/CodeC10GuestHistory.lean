/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestPrivacy

/-! All successful service steps of one guest invocation, including
non-asset services. Each entry records its instruction count and the
register bank at the host boundary. The list is for internal verification.
It contains no raw memory, but its register values may be sensitive. -/
namespace SoraSwap.CodeC10GuestHistory
open CodeC10Guest (Context State setup initial step commit nextOrdinal run execute action current)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10ByteTrace (Trail)
open CodeC10GuestISA (Action lower)
open CodeC10GuestPrivacy (Same Fresh)
open CodeC10Region (Memory)
open CodeC10Image (File Root)

structure Occurrence where
  cut : Nat
  id : Nat
  trail : Trail
  regs : Bank
  ordinal : Nat

def entry (i : Nat) (s : State) (id : Nat) : Occurrence :=
  ⟨i,id,s.trail,current s,s.ordinal⟩

def serviceId : Action → Option Nat
  | .service id => some id
  | _ => none

def service (c : Context) (s : State) := (action c s).bind serviceId

def prepend (head : Option Nat) (i : Nat) (s : State) (xs : List Occurrence) :=
  match head with
  | some id => entry i s id :: xs
  | none => xs

def scan (c : Context) : Nat → Nat → State → Option (List Occurrence)
  | 0,_,_ => some []
  | n+1,i,s => do
    let u ← step c s
    let xs ← scan c n (i+1) u
    return prepend (service c s) i s xs

/-- Record exactly the services in steps [0,n). A service at step n
has not yet succeeded. If any step fails, the whole collection fails. -/
def collect (c : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat) :=
  (setup c r b).bind fun d => scan c n 0 (initial c r b m d)

variable {c : Context} {r : Root} {b : Bank} {m l : Memory}
  {s u : State} {i j n id : Nat} {v : Occurrence} {xs : List Occurrence}

theorem lowered {f : File} {inst : CodeC10Word.Inst} :
    lower f inst = some (.service id) ↔ inst = .syscall id := by
  constructor
  · intro h
    unfold lower at h
    split at h <;> simp [Option.map_eq_some_iff] at h
    rw [h]
  · rintro rfl
    rfl

theorem service_iff {a : Action} : serviceId a = some id ↔ a = .service id := by
  cases a <;> simp [serviceId]

theorem fetched : service c s = some id ↔
    fetchAt c.image.file s.trail.frame.pc = some (.syscall id) := by
  simp only [service,action,Option.bind_eq_some_iff,service_iff,exists_eq_right,lowered]

theorem change {a : Action} :
    nextOrdinal n a = n + (serviceId a).isSome.toNat := by
  cases a <;> rfl

theorem increment (ok : step c s = some u) :
    u.ordinal = s.ordinal + (service c s).isSome.toNat := by
  simp only [step,commit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,a,eff,_,_,_,_,_,_,rfl⟩ := ok
  simp only [service,eff,Option.bind_some,change]

theorem uncons (ok : scan c (n+1) i s = some xs) :
    ∃ u ys, step c s = some u ∧ scan c n (i+1) u = some ys ∧ xs = prepend (service c s) i s ys := by
  simp only [scan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨u,h,ys,tail,rfl⟩ := ok
  exact ⟨u,ys,h,tail,rfl⟩

theorem hasRun (ok : scan c n i s = some xs) :
    ∃ u, run c n s = some u ∧ u.ordinal = s.ordinal + xs.length := by
  induction n generalizing i s xs with
  | zero =>
    cases Option.some.inj ok
    exact ⟨_,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,ys,hit,tail,rfl⟩ := uncons ok
    obtain ⟨u,ran,last⟩ := ih tail
    refine ⟨u,Option.bind_eq_some_iff.mpr ⟨v,hit,ran⟩,?_⟩
    rw [last,increment hit]
    generalize service c s = head
    cases head <;> simp [prepend] <;> omega

theorem hasScan (ok : run c n s = some u) (i : Nat) :
    ∃ xs, scan c n i s = some xs := by
  induction n generalizing s i with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨v,hit,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,seen⟩ := ih tail (i+1)
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨v,hit,Option.bind_eq_some_iff.mpr ⟨xs,seen,rfl⟩⟩⟩

theorem ordinals (ok : scan c n i s = some xs) (atIndex : xs[j]? = some v) :
    v.ordinal = s.ordinal + j := by
  induction n generalizing i s xs j with
  | zero =>
    cases Option.some.inj ok
    simp at atIndex
  | succ n ih =>
    obtain ⟨u,ys,hit,tail,rfl⟩ := uncons ok
    have inc := increment hit
    generalize service c s = head at atIndex inc
    cases head with
    | none =>
      rw [prepend] at atIndex
      simp at inc
      exact (ih tail atIndex).trans (by rw [inc])
    | some id =>
      rw [prepend] at atIndex
      simp at inc
      cases j with
      | zero =>
        cases Option.some.inj atIndex
        rfl
      | succ j =>
        rw [List.getElem?_cons_succ] at atIndex
        exact (ih tail atIndex).trans (by omega)

theorem members (ok : scan c n i s = some xs) :
    v ∈ xs ↔ ∃ k < n, ∃ t id, run c k s = some t ∧
      fetchAt c.image.file t.trail.frame.pc = some (.syscall id) ∧ v = entry (i+k) t id := by
  induction n generalizing s i xs with
  | zero =>
    cases Option.some.inj ok
    simp
  | succ n ih =>
    obtain ⟨u,ys,hit,tail,rfl⟩ := uncons ok
    have first : v ∈ prepend (service c s) i s ys ↔
        (∃ id, service c s = some id ∧ v = entry i s id) ∨ v ∈ ys := by
      generalize service c s = head
      cases head <;> simp [prepend]
    rw [first,ih tail]
    constructor
    · rintro (⟨id,seen,rfl⟩ | ⟨k,lt,t,id,ran,seen,rfl⟩)
      · exact ⟨0,Nat.succ_pos _,s,id,rfl,fetched.mp seen,rfl⟩
      · exact ⟨k+1,by omega,t,id,Option.bind_eq_some_iff.mpr ⟨u,hit,ran⟩,seen,
          by rw [show i+1+k = i+(k+1) by omega]⟩
    · rintro ⟨k,lt,t,id,ran,seen,rfl⟩
      cases k with
      | zero =>
        cases Option.some.inj ran
        exact .inl ⟨id,fetched.mpr seen,rfl⟩
      | succ k =>
        rw [run,hit,Option.bind_some] at ran
        exact .inr ⟨k,by omega,t,id,ran,seen,by rw [show i+1+k = i+(k+1) by omega]⟩

theorem orderedScan (ok : scan c n i s = some xs) :
    xs.Pairwise (fun x y => x.cut < y.cut) := by
  induction n generalizing i s xs with
  | zero =>
    cases Option.some.inj ok
    exact .nil
  | succ n ih =>
    obtain ⟨u,ys,_,tail,rfl⟩ := uncons ok
    generalize service c s = head
    cases head with
    | none => exact ih tail
    | some id =>
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro v mem
      obtain ⟨k,_,t,key,_,_,rfl⟩ := (members tail).mp mem
      dsimp only [entry]
      omega

/-- A failed prefix cannot yield a shorter successful history. -/
theorem counted (ok : collect c r b m n = some xs) :
    ∃ u, execute c r b m n = some u ∧ u.ordinal = xs.length := by
  obtain ⟨d,init,seen⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,ran,count⟩ := hasRun seen
  exact ⟨u,Option.bind_eq_some_iff.mpr ⟨d,init,ran⟩,count.trans (Nat.zero_add _)⟩

theorem collected (ok : execute c r b m n = some u) :
    ∃ xs, collect c r b m n = some xs ∧ xs.length = u.ordinal := by
  obtain ⟨d,init,ran⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,scanOk⟩ := hasScan ran 0
  have seen : collect c r b m n = some xs := Option.bind_eq_some_iff.mpr ⟨d,init,scanOk⟩
  obtain ⟨t,e,count⟩ := counted seen
  cases Option.some.inj (e.symm.trans ok)
  exact ⟨xs,seen,count.symm⟩

theorem ordered (ok : collect c r b m n = some xs) :
    xs.Pairwise (fun x y => x.cut < y.cut) := by
  obtain ⟨_,_,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact orderedScan seen

theorem ordinal (ok : collect c r b m n = some xs) (hit : xs[j]? = some v) :
    v.ordinal = j := by
  obtain ⟨_,_,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact (ordinals seen hit).trans (Nat.zero_add _)

/-- Forward, each recorded call was reached at its exact instruction.
Backward, every successfully stepped service occurs at its actual ordinal. -/
theorem indexed (ok : collect c r b m n = some xs) :
    xs[j]? = some v ↔ ∃ i < n, ∃ s id, execute c r b m i = some s ∧
      fetchAt c.image.file s.trail.frame.pc = some (.syscall id) ∧
      s.ordinal = j ∧ v = entry i s id := by
  obtain ⟨d,init,seen⟩ := Option.bind_eq_some_iff.mp ok
  constructor
  · intro hit
    have mem := List.mem_of_getElem? hit
    obtain ⟨k,lt,t,key,ran,call,eq⟩ := (members seen).mp mem
    rw [Nat.zero_add] at eq
    subst v
    exact ⟨k,lt,t,key,Option.bind_eq_some_iff.mpr ⟨d,init,ran⟩,call,ordinal ok hit,rfl⟩
  · rintro ⟨k,lt,t,key,ran,call,rfl,rfl⟩
    rw [execute,init,Option.bind_some] at ran
    have mem : entry k t key ∈ xs :=
      (members seen).mpr ⟨k,lt,t,key,ran,call,by rw [Nat.zero_add]⟩
    obtain ⟨l,hit⟩ := List.mem_iff_getElem?.mp mem
    exact (show t.ordinal = l from ordinal ok hit).symm ▸ hit

theorem same (eq : Same s u) : scan c n i s = scan c n i u := by
  induction n generalizing i s u with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan]
    have mark : service c s = service c u := by
      simp only [service,CodeC10GuestPrivacy.actions eq]
    have stamp : ∀ ys, prepend (service c s) i s ys = prepend (service c u) i u ys := by
      intro ys
      rw [mark]
      generalize service c u = head
      cases head <;> simp only [prepend,entry,eq.trail,eq.ordinal,CodeC10GuestPrivacy.bank eq]
    cases h : step c s with
    | none =>
      cases hu : step c u with
      | none => rfl
      | some y =>
        obtain ⟨_,impossible,_⟩ := CodeC10GuestPrivacy.lockstep (CodeC10GuestPrivacy.symm eq) y hu
        rw [h] at impossible
        contradiction
    | some x =>
      obtain ⟨y,hu,rel⟩ := CodeC10GuestPrivacy.lockstep eq x h
      simp only [hu,bind,Option.bind_some,ih rel,stamp]

theorem hidden {d} (init : setup c r b = some d) (fresh : Fresh d m l) (n : Nat) :
    collect c r b m n = collect c r b l n := by
  rw [collect,collect,init,Option.bind_some,Option.bind_some]
  exact same (CodeC10GuestPrivacy.start fresh)

end SoraSwap.CodeC10GuestHistory

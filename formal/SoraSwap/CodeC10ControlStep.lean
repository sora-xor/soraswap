/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10BytePC

/-! Executable strict control projection for the C10 subset. Inputs are register
observations at instruction boundaries. A successful projection still requires
the VM's other checks (including gas, call metadata and host success). -/
namespace SoraSwap.CodeC10ControlStep
open CodeC10BytePC (Word address sentinel align relative index)
open CodeC10Image (File Root text raw Certified)
open CodeC10Word (Inst decode)
open CodeC10Control (project instruction)
open CodeFlow (State edges)
open CodeC10Flow (Step)

abbrev Bank := Nat → Word

structure Frame where
  pc : Word
  stack : List Word
  deriving DecidableEq, Repr

inductive Outcome where
  | go (dest : Frame) (link : Option Word)
  | returned
  | aborted (service : Nat)
  deriving DecidableEq, Repr

def read (b : Bank) (reg : Nat) : Word := if reg = 0 then 0 else b reg

def taken (op : Nat) (x y : Word) : Bool :=
  if op = 0x40 then x == y
  else if op = 0x41 then x != y
  else if op = 0x42 then decide (x.toInt < y.toInt)
  else if op = 0x43 then decide (x.toInt ≥ y.toInt)
  else if op = 0x44 then decide (x.toNat < y.toNat)
  else if op = 0x45 then decide (x.toNat ≥ y.toNat)
  else false

def expected (f : File) (u : Frame) := u.stack.headD (sentinel f)

/-- Only a predicate result can depend on the observed register bank.
The return predicate uses the aligned link, never the unmasked value. -/
def vote (f : File) (u : Frame) (b : Bank) : Inst → Bool
  | .branch op x y _ => taken op (read b x) (read b y)
  | .immediate 0x48 0 1 0 => align f (read b 1) == expected f u
  | _ => false

def transfer (u : Frame) (link : Nat) (k : Int) : Option Outcome :=
  let dst := relative u.pc k
  if link = 0 then some (.go ⟨dst,u.stack⟩ none)
  else if link = 1 then some (.go ⟨dst,(u.pc + 4)::u.stack⟩ (some (u.pc + 4)))
  else none

def resume (f : File) (u : Frame) (allowed : Bool) : Option Outcome :=
  if allowed then
    if expected f u = sentinel f then some .returned
    else some (.go ⟨expected f u,u.stack.tail⟩ none)
  else none

def fall (u : Frame) : Option Outcome := some (.go ⟨u.pc + 4,u.stack⟩ none)

def execute (f : File) (u : Frame) (answer : Bool) : Inst → Option Outcome
  | .branch _ _ _ k => if answer then some (.go ⟨relative u.pc k,u.stack⟩ none) else fall u
  | .jal link k => transfer u link k
  | .jump link k => transfer u link.toNat k
  | .immediate op dst src k =>
    if op = 0x48 then
      if dst = 0 ∧ src = 1 ∧ k = 0 then resume f u answer else none
    else fall u
  | .syscall id => if id = 2 ∨ id = 4 then some (.aborted id) else fall u
  | .halt => none
  | _ => fall u

def fetchAt (f : File) (pc : Word) : Option Inst :=
  (index f pc).bind fun i => decode (raw f i)

def tick (f : File) (u : Frame) (b : Bank) : Option Outcome :=
  (fetchAt f u.pc).bind fun inst => execute f u (vote f u b inst) inst

def lift (f : File) (s : State) : Frame := ⟨address f s.pc,s.stack.map (address f)⟩

def writeLink (f : File) (pc : Nat) : CodeFlow.Inst → Option Word
  | .call _ => some (address f (pc + 1))
  | _ => none

def Models (f : File) (s : State) : Outcome → Prop
  | .go dest link => ∃ t, Step (text f) s t ∧ dest = lift f t ∧
      link = writeLink f s.pc (instruction (text f) s.pc)
  | .returned => instruction (text f) s.pc = .ret ∧ s.stack = []
  | .aborted id => instruction (text f) s.pc = .host id ∧ (id = 2 ∨ id = 4)

variable {f : File} {rs : List Root} {s : State} {result : Outcome} {b : Bank}
  {i link : Nat} {inst : Inst} {k : Int} {answer : Bool}

theorem fetched (ok : Certified f rs) (live : s.pc < (text f).size) :
    fetchAt f (lift f s).pc = decode (raw f s.pc) := by
  have eq := (CodeC10BytePC.lookup (CodeC10BytePC.fits ok) (pc := address f s.pc)).mpr ⟨live,rfl⟩
  simp only [fetchAt,lift,eq,Option.bind_some]

theorem alignedReturn (f : File) (u : Frame) (b : Bank) :
    execute f u (vote f u b (.immediate 0x48 0 1 0)) (.immediate 0x48 0 1 0) =
      if align f (b 1) = expected f u then
        if expected f u = sentinel f then some .returned
        else some (.go ⟨align f (b 1),u.stack.tail⟩ none)
      else none := by
  simp only [execute,vote,resume,read,beq_iff_eq,↓reduceIte,and_self]
  split <;> simp_all

theorem ordinary (hit : instruction (text f) s.pc = .next)
    (go : fall (lift f s) = some result) : Models f s result := by
  have eq := Option.some.inj go
  subst result
  refine ⟨⟨s.pc+1,s.stack⟩,.ordinary ?_ ?_,?_,?_⟩
  · simp [hit]
  · simp [hit,edges]
  · simp only [lift,CodeC10BytePC.plusFour]
  · rw [hit]; rfl

theorem target {make : Nat → CodeFlow.Inst}
    (hit : instruction (text f) i = CodeC10Control.target i k make)
    (good : instruction (text f) i ≠ .bad) :
    ∃ j, relative (address f i) k = address f j ∧ instruction (text f) i = make j := by
  obtain ⟨j,d,eq⟩ := CodeC10Control.offset make _ good hit.symm
  exact ⟨j,CodeC10BytePC.displacement d,eq.symm⟩

theorem jumps (hit : instruction (text f) s.pc = CodeC10Control.jump s.pc link k)
    (good : instruction (text f) s.pc ≠ .bad)
    (go : transfer (lift f s) link k = some result) : Models f s result := by
  unfold CodeC10Control.jump at hit
  unfold transfer at go
  by_cases zero : link = 0
  · rw [ite_eq_left zero] at hit
    simp only [zero,↓reduceIte,Option.some.injEq] at go
    obtain ⟨j,dst,eq⟩ := target hit good
    subst result
    refine ⟨⟨j,s.stack⟩,.ordinary ?_ ?_,?_,?_⟩
    · simp [eq]
    · simp [eq,edges]
    · simp only [lift,dst]
    · rw [eq]; rfl
  · rw [ite_eq_right zero] at hit
    by_cases one : link = 1
    · rw [ite_eq_left one] at hit
      simp only [ite_eq_right zero,ite_eq_left one,Option.some.injEq] at go
      obtain ⟨j,dst,eq⟩ := target hit good
      subst result
      refine ⟨⟨j,(s.pc+1)::s.stack⟩,.enter eq,?_,?_⟩
      · simp only [lift,List.map_cons,dst,CodeC10BytePC.plusFour]
      · rw [eq]
        exact congrArg some (CodeC10BytePC.plusFour f s.pc)
    · rw [ite_eq_right one] at hit
      contradiction

theorem conditional (hit : instruction (text f) s.pc = CodeC10Control.target s.pc k .branch)
    (good : instruction (text f) s.pc ≠ .bad)
    (go : (if answer then some (.go ⟨relative (lift f s).pc k,(lift f s).stack⟩ none)
      else fall (lift f s)) = some result) : Models f s result := by
  obtain ⟨j,dst,eq⟩ := target hit good
  split at go
  · have e := Option.some.inj go
    subst result
    refine ⟨⟨j,s.stack⟩,.ordinary ?_ ?_,?_,?_⟩
    · simp [eq]
    · simp [eq,edges]
    · simp only [lift,dst]
    · rw [eq]; rfl
  · have e := Option.some.inj go
    subst result
    refine ⟨⟨s.pc+1,s.stack⟩,.ordinary ?_ ?_,?_,?_⟩
    · simp [eq]
    · simp [eq,edges]
    · simp only [lift,CodeC10BytePC.plusFour]
    · rw [eq]; rfl

theorem returns (ok : Certified f rs) (stored : ∀ j ∈ s.stack, j < (text f).size)
    (hit : instruction (text f) s.pc = .ret)
    (go : resume f (lift f s) answer = some result) : Models f s result := by
  unfold resume at go
  split at go
  · cases s with
    | mk i stack =>
      cases stack with
      | nil =>
        simp only [expected,lift,List.map_nil,List.headD_nil,↓reduceIte,Option.some.injEq] at go
        subst result
        exact ⟨hit,rfl⟩
      | cons j tail =>
        have ne := CodeC10BytePC.below (CodeC10BytePC.fits ok) (stored j List.mem_cons_self)
        simp only [expected,lift,List.map_cons,List.headD_cons,ne,↓reduceIte,Option.some.injEq] at go
        subst result
        refine ⟨⟨j,tail⟩,.leave hit,rfl,?_⟩
        rw [hit]; rfl
  · contradiction

theorem service {id : Nat} (hit : instruction (text f) s.pc = .host id)
    (go : execute f (lift f s) answer (.syscall id) = some result) : Models f s result := by
  simp only [execute] at go
  split at go
  · rename_i stop
    have eq := Option.some.inj go
    subst result
    exact ⟨hit,stop⟩
  · rename_i keep
    have normal : id ≠ 4 := fun eq => keep (Or.inr eq)
    have eq := Option.some.inj go
    subst result
    refine ⟨⟨s.pc+1,s.stack⟩,.ordinary ?_ ?_,?_,?_⟩
    · simp [hit]
    · simp [hit,edges,normal]
    · simp only [lift,CodeC10BytePC.plusFour]
    · rw [hit]; rfl

theorem projectStep (ok : Certified f rs) (stored : ∀ j ∈ s.stack, j < (text f).size)
    (hit : instruction (text f) s.pc = project s.pc inst)
    (good : instruction (text f) s.pc ≠ .bad)
    (go : execute f (lift f s) answer inst = some result) : Models f s result := by
  cases inst with
  | branch => exact conditional (answer := answer) hit good go
  | jal => exact jumps hit good go
  | jump => exact jumps hit good go
  | syscall => exact service hit go
  | halt => contradiction
  | immediate op dst src v =>
    simp only [project] at hit
    simp only [execute] at go
    split at hit
    · rename_i yes
      rw [ite_eq_left yes] at go
      split at hit
      · rename_i valid
        rw [ite_eq_left valid] at go
        exact returns ok stored hit go
      · contradiction
    · rename_i no
      rw [ite_eq_right no] at go
      exact ordinary hit go
  | _ => exact ordinary hit go

theorem refines (ok : Certified f rs) (live : s.pc < (text f).size)
    (stored : ∀ j ∈ s.stack, j < (text f).size)
    (go : tick f (lift f s) b = some result) : Models f s result := by
  obtain ⟨v,decodeEq,_,proj⟩ := CodeC10Image.canonical ok live
  rw [tick,fetched ok live,decodeEq] at go
  have good : instruction (text f) s.pc ≠ .bad := by
    obtain ⟨_,valid⟩ := ok.flow
    have adm := valid.word _ live
    intro bad
    rw [bad] at adm
    contradiction
  exact projectStep (answer := vote f (lift f s) b v) ok stored proj good go

end SoraSwap.CodeC10ControlStep

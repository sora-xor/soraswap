/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10StateTrace
import SoraSwap.CodeC10PrincipalBatch
import SoraSwap.CodeC10MoveEvidence

/-!
The successful C10 fund_reserve route, including all host boundaries
from the positive-amount test through the final state write. The route
has no state write before the global transfer, no child dispatch and no
extra asset operation. After the transfer it adds the transferred amount
to the recorded reserve and stores that sum. This is its only state write.
-/
namespace SoraSwap.CodeC10ReserveTrace
open CodeC10StateTrace (Edge visit trace Reached)
open CodeC10GuestCalls (Invocation)
open CodeC10Guest (current)
open CodeC10BytePC (Word)
open CodeC10Image (File)
open CodeC10MemoryPort (fetch)
open CodeC10Literals (start)

def schedule : List (Nat × Nat) :=
  [(11,0x1014e),(16,0xa4),(19,0x50),(22,0x10036),(45,0xe0),(48,0xe0),(49,0x5f),
   (56,0x50),(59,0x10036),(67,0xe0),(70,0xe0),(73,0xe0),(76,0xe0),(79,0xe0),(82,0x2c),
   (97,0x50),(100,0x10036),(107,0x10143),(112,0x10035),(115,0x51)]

def scheduleOf (xs : List Edge) := xs.map fun e => (e.cut,e.id)

def image (f : File) :=
  f.owner = "cover.policy_manager" ∧
  CodeC10Literals.numeric f 23 ⟨.quantity,0,0⟩ ∧
  CodeC10Data.valid f ⟨27,"CoverAccount",none,1,.account⟩ ∧
  CodeC10Data.valid f ⟨46,"CoverSettlementAsset",none,47,.asset⟩ ∧
  CodeC10Data.valid f ⟨51,"CoverReserveBalance",none,15,.quantity⟩

instance (f : File) : Decidable (image f) := by unfold image; infer_instance

def literal (f : File) (i : Nat) : Word := BitVec.ofNat 64 (start f i - 48)

def arg (xs : List Edge) (i r : Nat) :=
  (xs[i]?.map fun e => current e.before r).getD (0 : Word)

def result (xs : List Edge) (i : Nat) :=
  (xs[i]?.map fun e => current e.after 10).getD (0 : Word)

def field (xs : List Edge) (i offset : Nat) :=
  xs[i]?.bind fun e => fetch e.after.space ((current e.after 10).toNat + offset)

def readPair (xs : List Edge) (f : File) (i name schema : Nat) (value : Word) :=
  arg xs i 10 = literal f name ∧ result xs i ≠ 0 ∧
  arg xs (i+1) 10 = literal f schema ∧ arg xs (i+1) 11 = result xs i ∧
  result xs (i+1) ≠ 0 ∧ field xs (i+1) 0 = some 1 ∧ field xs (i+1) 8 = some value

instance (xs : List Edge) (f : File) (i name schema : Nat) (value : Word) :
    Decidable (readPair xs f i name schema value) := by unfold readPair; infer_instance

def guards (j : Invocation) (xs : List Edge) :=
  j.regs 11 = 1 ∧
  arg xs 0 10 = CodeC10WordMemory.load j.mem (j.regs 10).toNat ∧
  arg xs 0 11 = literal j.image.file 23 ∧ result xs 0 = 1 ∧
  result xs 1 = arg xs 4 10 ∧
  readPair xs j.image.file 2 27 1 (arg xs 5 10) ∧
  arg xs 6 10 = result xs 5 ∧ arg xs 6 11 = result xs 4 ∧ result xs 6 = 0 ∧
  readPair xs j.image.file 7 46 47 (arg xs 11 10)

instance (j : Invocation) (xs : List Edge) : Decidable (guards j xs) := by unfold guards; infer_instance

def publication (xs : List Edge) :=
  arg xs 9 10 = result xs 1 ∧ arg xs 10 10 = arg xs 5 10 ∧
  arg xs 12 10 = arg xs 0 10 ∧ arg xs 13 10 = 0 ∧ result xs 13 = 0 ∧
  arg xs 14 10 = result xs 9 ∧ arg xs 14 11 = result xs 10 ∧
  arg xs 14 12 = result xs 11 ∧ arg xs 14 13 = result xs 12 ∧ arg xs 14 14 = result xs 13

instance (xs : List Edge) : Decidable (publication xs) := by unfold publication; infer_instance

/-- The guest word that register `r` addresses when service `i` starts. -/
def input (xs : List Edge) (i r : Nat) :=
  xs[i]?.bind fun e => fetch e.before.space (current e.before r).toNat

/-- The addends are the decoded recorded reserve and the amount whose
    published copy the transfer uses. The state write receives the
    encoding of their sum under the name it was read from. -/
def accounting (xs : List Edge) (f : File) :=
  readPair xs f 15 51 15 (arg xs 17 10) ∧ arg xs 17 11 = arg xs 0 10 ∧
  arg xs 18 10 = literal f 15 ∧ input xs 18 11 = some (result xs 17) ∧
  arg xs 19 10 = literal f 51 ∧ arg xs 19 11 = result xs 18

instance (xs : List Edge) (f : File) : Decidable (accounting xs f) := by
  unfold accounting; infer_instance

def check (j : Invocation) : Option (List Edge) := do
  guard (j.source.name = "cover.policy_manager.fund_reserve" ∧
    j.steps = 127 ∧ j.done.isSome = true ∧ image j.image.file)
  let xs ← trace j
  guard (scheduleOf xs = schedule ∧ guards j xs ∧ publication xs ∧ accounting xs j.image.file)
  return xs

def reads (xs : List Edge) :=
  (scheduleOf xs).filter fun a => a.2 ∈ [0x50,0x51,0x52,0x10031,0x10032,0x10033,0x10034,0xa9]

variable {j : Invocation} {xs : List Edge}

structure Route (j : Invocation) (xs : List Edge) : Prop where
  root : j.source.name = "cover.policy_manager.fund_reserve"
  count : j.steps = 127
  completed : j.done.isSome = true
  layout : image j.image.file
  collected : trace j = some xs
  history : j.history = some (xs.map visit)
  reached : ∀ x ∈ xs, Reached j x
  order : xs.Pairwise (fun x y => x.cut < y.cut)
  ordinals : ∀ (k : Nat) (x : Edge), xs[k]? = some x → x.before.ordinal = k
  sequence : scheduleOf xs = schedule
  state : reads xs = [(19,0x50),(56,0x50),(97,0x50),(115,0x51)]
  conditions : guards j xs
  sent : publication xs
  recorded : accounting xs j.image.file

theorem route (ok : check j = some xs) : Route j xs := by
  simp only [check,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,first,ys,got,_,last,rfl⟩ := ok
  simp [guard] at first last
  obtain ⟨a,b,c,d⟩ := first
  obtain ⟨shape,tests,pub,book⟩ := last
  obtain ⟨h,r,o,i,_⟩ := CodeC10StateTrace.exactTrace got
  refine ⟨a,b,c,d,got,h,r,o,i,shape,?_,tests,pub,book⟩
  rw [reads,shape]
  decide +kernel

theorem transfer (ok : Route j xs) :
    ∃ x, xs[14]? = some x ∧ x.cut = 82 ∧ x.id = 0x2c ∧
      Reached j x ∧ x.before.ordinal = 14 ∧
      CodePublish.frame 0x2c (current x.before) =
        [result xs 9,result xs 10,result xs 11,result xs 12,0] := by
  have at14 := congrArg (fun l => l[14]?) ok.sequence
  change (xs.map _)[14]? = some (82,0x2c) at at14
  rw [List.getElem?_map] at at14
  obtain ⟨x,hit,h⟩ := Option.map_eq_some_iff.mp at14
  obtain ⟨pc,id⟩ := Prod.mk.inj h
  refine ⟨x,hit,pc,id,ok.reached x (List.mem_of_getElem? hit),ok.ordinals _ _ hit,?_⟩
  obtain ⟨_,_,_,_,z,a,b,c,d,e⟩ := ok.sent
  rw [← a,← b,← c,← d,← z,← e]
  simp only [arg,hit,Option.map_some,Option.getD_some]
  rfl

/-- The word added to the recorded reserve is the word whose published
    copy the transfer moves, and the stored sum is the result of that addition. -/
theorem increased (ok : Route j xs) :
    arg xs 17 11 = arg xs 12 10 ∧ arg xs 14 13 = result xs 12 ∧
    field xs 16 8 = some (arg xs 17 10) ∧ input xs 18 11 = some (result xs 17) ∧
    arg xs 19 10 = arg xs 15 10 ∧ arg xs 19 11 = result xs 18 := by
  obtain ⟨⟨name,_,_,_,_,_,value⟩,amount,_,sum,key,stored⟩ := ok.recorded
  obtain ⟨_,_,same,_,_,_,_,_,sent,_⟩ := ok.sent
  exact ⟨amount.trans same.symm,sent,value,sum,key.trans name.symm,stored⟩

end SoraSwap.CodeC10ReserveTrace

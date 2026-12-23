/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10StateTrace
import SoraSwap.CodeC10PrincipalBatch
import SoraSwap.CodeC10MoveEvidence

/-!
The successful C10 fund_reserve route, including all host boundaries
from the positive-amount test through the global transfer. The route
has no intervening state write, child dispatch or extra asset operation.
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
   (56,0x50),(59,0x10036),(67,0xe0),(70,0xe0),(73,0xe0),(76,0xe0),(79,0xe0),(82,0x2c)]

def scheduleOf (xs : List Edge) := xs.map fun e => (e.cut,e.id)

def image (f : File) :=
  f.owner = "cover.policy_manager" ∧
  CodeC10Literals.numeric f 23 ⟨.quantity,0,0⟩ ∧
  CodeC10Data.valid f ⟨27,"CoverAccount",none,1,.account⟩ ∧
  CodeC10Data.valid f ⟨45,"CoverSettlementAsset",none,46,.asset⟩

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
  readPair xs j.image.file 7 45 46 (arg xs 11 10)

instance (j : Invocation) (xs : List Edge) : Decidable (guards j xs) := by unfold guards; infer_instance

def publication (xs : List Edge) :=
  arg xs 9 10 = result xs 1 ∧ arg xs 10 10 = arg xs 5 10 ∧
  arg xs 12 10 = arg xs 0 10 ∧ arg xs 13 10 = 0 ∧ result xs 13 = 0 ∧
  arg xs 14 10 = result xs 9 ∧ arg xs 14 11 = result xs 10 ∧
  arg xs 14 12 = result xs 11 ∧ arg xs 14 13 = result xs 12 ∧ arg xs 14 14 = result xs 13

instance (xs : List Edge) : Decidable (publication xs) := by unfold publication; infer_instance

def check (j : Invocation) : Option (List Edge) := do
  guard (j.source.name = "cover.policy_manager.fund_reserve" ∧
    j.steps = 107 ∧ j.done.isSome = true ∧ image j.image.file)
  let xs ← trace j
  guard (scheduleOf xs = schedule ∧ guards j xs ∧ publication xs)
  return xs

def reads (xs : List Edge) :=
  (scheduleOf xs).filter fun a => a.2 ∈ [0x50,0x51,0x52,0x10031,0x10032,0x10033,0x10034,0xa9]

variable {j : Invocation} {xs : List Edge}

structure Route (j : Invocation) (xs : List Edge) : Prop where
  root : j.source.name = "cover.policy_manager.fund_reserve"
  count : j.steps = 107
  completed : j.done.isSome = true
  layout : image j.image.file
  collected : trace j = some xs
  history : j.history = some (xs.map visit)
  reached : ∀ x ∈ xs, Reached j x
  order : xs.Pairwise (fun x y => x.cut < y.cut)
  ordinals : ∀ (k : Nat) (x : Edge), xs[k]? = some x → x.before.ordinal = k
  sequence : scheduleOf xs = schedule
  state : reads xs = [(19,0x50),(56,0x50)]
  conditions : guards j xs
  sent : publication xs

theorem route (ok : check j = some xs) : Route j xs := by
  simp only [check,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,first,ys,got,_,last,rfl⟩ := ok
  simp [guard] at first last
  obtain ⟨a,b,c,d⟩ := first
  obtain ⟨shape,tests,pub⟩ := last
  obtain ⟨h,r,o,i,_⟩ := CodeC10StateTrace.exactTrace got
  refine ⟨a,b,c,d,got,h,r,o,i,shape,?_,tests,pub⟩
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

end SoraSwap.CodeC10ReserveTrace

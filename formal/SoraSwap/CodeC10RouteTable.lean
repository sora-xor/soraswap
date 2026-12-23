/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Router
import SoraSwap.CodeC10Policy
import SoraSwap.CodeRouteTable

/-! Both arms of each direction test and all public wrappers, including
the direct quote path. Each transfer amount and history result points
to the corresponding child call. The history function is an ABI boundary. -/
namespace SoraSwap.CodeC10RouteTable
open CodeC10Router
open CodeRouteMachine (Program schema)
open CodeRouteTable (Method methods scale direction fields)
open CodeQuoteIR (Expr Shape)
open CodeC10Image (File Root)
open CodeC10Policy (Loaded)

def pc : Method → Nat
  | .direct => 1155
  | .base => 1390
  | .quoteSide => 1413
  | .swap => 1436

def root (m : Method) : Root :=
  ⟨m.name,4 * pc m,if m = .direct then 16 else 17⟩

def debit (base : Bool) := if base then 1520 else 1623
def credit (base : Bool) := if base then 1574 else 1677
def swap (base : Bool) := if base then 1539 else 1642

def checkScale (asset : Nat) : Program :=
  .invoke 2093 116 [.field asset]
    (.branch (.eq (.floor (.arg 0) (.result 2093 0)) (.arg 0)) (.done (.num 0)) .abort)

def validate : Program :=
  let test := Program.branch direction (checkScale 14) (checkScale 15)
  .branch (.intEq (.field 12) (.num 0))
    (.branch (.lt (.num 0) (.arg 0))
      (.branch (.intEq (.arg 1) (.num 0)) test (.branch direction test .abort)) .abort) .abort

def leg (base : Bool) : Program :=
  let pc := swap base
  let paid := Expr.result pc 0
  .transfer (debit base) (.field 0) (.field 16) (.field (if base then 14 else 15)) (.arg 0)
    (.pool pc (if base then 41 else 43) (.field 18) [.arg 0,.arg 2]
      (.transfer (credit base) (.field 16) (.field 0) (.field (if base then 15 else 14)) paid
        (.invoke (if base then 1584 else 1687) 1215 [.field 0,.arg 1,.arg 0,paid,.arg 2]
          (.done paid))))

def route : Program :=
  .invoke 1480 2027 [.arg 0,.arg 1] (.branch direction (leg true) (leg false))

def direct : Program :=
  .invoke 1176 2027 [.arg 0,.arg 1]
    (.pool 1198 39 (.field 18) [.arg 0,.arg 1,.arg 2,.num 1] (.done (.result 1198 0)))

def wrap (pc : Nat) (dir minimum : Expr) : Program :=
  .invoke pc 1459 [.arg 0,dir,minimum] (.done (.result pc 0))

def program : Nat → Program
  | 116 => scale
  | 1155 => direct
  | 1390 => wrap 1404 (.num 1) (.arg 1)
  | 1413 => wrap 1427 (.num 0) (.arg 1)
  | 1436 => wrap 1450 (.arg 1) (.arg 2)
  | 1459 => route
  | 2027 => validate
  | _ => .abort

def numbers : List (Nat × NumericScalar.Scalar) := [
  (6,⟨.integer,0,0⟩),(8,⟨.integer,28,0⟩),(9,⟨.integer,1,0⟩),
  (29,⟨.quantity,0,0⟩),(30,⟨.decimal,1,0⟩)]

def typed (f : File) (a : Nat × String × Nat × Nat) :=
  CodeC10Literals.stateKey f a.1 a.2.1 ∧ schema a.1 = some a.2.2.1 ∧
    CodeC10Literals.schema f a.2.2.1 a.2.2.2

instance (f : File) (a : Nat × String × Nat × Nat) : Decidable (typed f a) := by
  unfold typed; infer_instance

def abi (f : File) (a : Shape) :=
  match a.root with
  | 116 => CodeC10Literals.callable f a [[5,8]] [[5,0]]
  | 2027 => CodeC10Literals.callable f a [[5,2],[5,0]] [[6]]
  | 1390 | 1413 => CodeC10Literals.callable f a [[5,2],[5,2]] [[5,2]]
  | 1155 | 1436 | 1459 => CodeC10Literals.callable f a [[5,2],[5,0],[5,2]] [[5,2]]
  | _ => false

def check (f : File) :=
  fields.all (fun a => decide (typed f a)) &&
  numbers.all (fun p => decide (CodeC10Literals.numeric f p.1 p.2)) &&
  CodeC10Literals.callable f ⟨1215,96,5,1⟩ [[5,7],[5,0],[5,2],[5,2],[5,2]] [[6]] &&
  functions.all fun a => abi f a && decide (extract f a.root = some (program a.root))

def member (x : Loaded) (m : Method) :=
  x.directory.any fun r => r.method == m.name && r.address == (root m).address && r.mask == (root m).mask

def owner := "dlmm.dlmm_router"

def scan (x : Loaded) :=
  x.file.owner != owner || check x.file && methods.all (member x)

structure Verified (f : File) : Prop where
  state : ∀ a ∈ fields, typed f a
  literals : ∀ a ∈ numbers, CodeC10Literals.numeric f a.1 a.2
  history : CodeC10Literals.callable f ⟨1215,96,5,1⟩ [[5,7],[5,0],[5,2],[5,2],[5,2]] [[6]] = true
  programs : ∀ a ∈ functions, abi f a = true ∧ extract f a.root = some (program a.root)

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = owner → Verified x.file ∧ ∀ m ∈ methods, member x m = true

theorem verified {files : List Loaded} (h : files.all scan = true) : All files := by
  intro x mem eq
  have yes := List.all_eq_true.mp h x mem
  simp [scan,eq,check,List.all_eq_true] at yes
  obtain ⟨⟨⟨⟨state,literals⟩,history⟩,programs⟩,members⟩ := yes
  exact ⟨⟨fun a => state a.1 a.2.1 a.2.2.1 a.2.2.2,fun a => literals a.1 a.2,history,programs⟩,members⟩

end SoraSwap.CodeC10RouteTable

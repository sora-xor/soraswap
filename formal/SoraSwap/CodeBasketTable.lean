/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketMachine
import SoraSwap.CodeBasketFields
import SoraSwap.CodeQuoteBinding

/-!
Ordered effects of the hub callers. The machine must recover the same
expressions, guards, state indices, call sites and complete return paths
from the compiled image, including the three independent zero skips.
-/
namespace SoraSwap.CodeBasketTable
open CodeBasketMachine
open CodeQuoteIR (Expr)
open CodeQuoteTable (sum)
open CodeImage (File)
open CodePolicy (Loaded)

def externalAccount : Path := [.forbid (.eq (.field 9) (.arg 0)),.done (.num 0)]
def owner : Path := [.require (.eq actor (.field 11)),.done (.num 0)]

def deposit : Path :=
  let m := Expr.result 852 0
  let a := Expr.result 852 1
  let b := Expr.result 852 2
  let c := Expr.result 852 3
  [.call 840 63 1 [actor],.call 852 2038 4 [.arg 0,.arg 1,.arg 2],
   .require (.lt (.num 0) m),
   .send 933 actor (.field 9) (.field 24) (.arg 0),
   .send 972 actor (.field 9) (.field 25) (.arg 1),
   .send 1011 actor (.field 9) (.field 26) (.arg 2),
   .mint 1031 actor (.field 22) m,
   .save 1054 27 (.add (.field 27) (.sub (.arg 0) a)),
   .save 1077 28 (.add (.field 28) (.sub (.arg 1) b)),
   .save 1100 29 (.add (.field 29) (.sub (.arg 2) c)),
   .save 1123 30 (.add (.field 30) a),
   .save 1146 31 (.add (.field 31) b),
   .save 1169 32 (.add (.field 32) c),
   .save 1192 2 (.add (.field 2) m),
   .save 1215 47 (.add (.field 47) (sum a b c)),.done m]

def burn : Path :=
  let x := Expr.result 222 0
  let y := Expr.result 222 1
  let z := Expr.result 222 2
  let a := Expr.result 222 3
  let b := Expr.result 222 4
  let c := Expr.result 222 5
  [.call 211 63 1 [actor],.call 222 2821 6 [.arg 0],.require (.lt (.num 0) (sum x y z)),
   .burn 270 actor (.field 22) (.arg 0),
   .send 309 (.field 9) actor (.field 24) x,
   .send 348 (.field 9) actor (.field 25) y,
   .send 387 (.field 9) actor (.field 26) z,
   .save 410 27 (.sub (.field 27) (.add x a)),
   .save 433 28 (.sub (.field 28) (.add y b)),
   .save 456 29 (.sub (.field 29) (.add z c)),
   .save 476 30 (.add (.field 30) a),
   .save 496 31 (.add (.field 31) b),
   .save 516 32 (.add (.field 32) c),
   .save 540 33 (.add (.add (.add (.field 33) a) b) c),
   .save 560 2 (.sub (.field 2) (.arg 0)),.done (sum x y z)]

def claim : Path :=
  let q := sum (.field 30) (.field 31) (.field 32)
  [.call 597 26 1 [],.call 602 100 1 [],.call 608 63 1 [.arg 0],
   .require (.lt (.num 0) q),.save 654 30 (.num 0),.save 663 31 (.num 0),.save 672 32 (.num 0),
   .send 711 (.field 9) (.arg 0) (.field 24) (.field 30),
   .send 750 (.field 9) (.arg 0) (.field 25) (.field 31),
   .send 789 (.field 9) (.arg 0) (.field 26) (.field 32),.done q]

def tolerance : Path :=
  [.call 3087 26 1 [],.call 3092 100 1 [],
   .require (.intLe (.num 0) (.arg 0)),.require (.intLe (.arg 0) (.num 10000)),
   .save 3114 66 (.arg 0),.done (.num 0)]

def program : Nat → Path
  | 63 => externalAccount
  | 100 => owner
  | 183 => burn
  | 580 => claim
  | 805 => deposit
  | 3074 => tolerance
  | _ => [.abort]

def read (f : File) := extract f CodeBasketFields.schema

def check (f : File) := functions.all fun a => decide (read f a.root = some (program a.root))

def scan (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

def Verified (file : File) :=
  ∀ pc, (shape pc).isSome = true → read file pc = some (program pc)

structure Checked (x : Loaded) : Prop where
  hub : x.file.owner = CodeRecipes.hub
  fields : CodeBasketFields.Checked x
  callers : Verified x.file
  quotes : ∀ slot, CodeQuoteBinding.Certified x slot ∧
    CodeResolved.Site x (CodeQuoteBinding.card slot) slot.order.job (fun _ => true)
      (CodeQuoteBinding.goal slot)

def Bundle (files : List Loaded) := ∃ x ∈ files, Checked x

theorem verified {files : List Loaded} (quotes : CodeQuoteBinding.Bundle files)
    (keys : CodeBasketFields.All files) (accepted : files.all scan = true) : Bundle files := by
  obtain ⟨x,mem,hub,calls⟩ := quotes
  refine ⟨x,mem,hub,keys x mem hub,?_,calls⟩
  have hit : check x.file = true := by simpa [scan,hub] using List.all_eq_true.mp accepted x mem
  intro pc found
  obtain ⟨f,test⟩ := Option.isSome_iff_exists.mp found
  have same : f.root = pc := by unfold shape at test; simpa using List.find?_some test
  rw [← same]
  exact of_decide_eq_true (List.all_eq_true.mp hit f (List.mem_of_find?_eq_some test))

theorem Checked.calculation {x : Loaded} (ok : Checked x) : CodeQuoteTable.Verified x.file :=
  (ok.quotes .minted).1.programs

end SoraSwap.CodeBasketTable

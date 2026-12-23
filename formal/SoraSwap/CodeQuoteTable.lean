/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteMachine
import SoraSwap.N3xExecution

/-!
Expected arithmetic, required tests and chronological call arguments
of the N3x hub. Results are zero-based offsets in the tuple returned
at the named call instruction. The kernel compares these terms to the
programs extracted from the current image.
-/
namespace SoraSwap.CodeQuoteTable
open CodeQuoteIR
open CodePolicy (Loaded)
open CodeQuoteMachine (extract)

def ensure (test : Expr) (next : Program) := Program.branch test next .abort

def initialized := ensure (.intEq (.field 4) (.num 1)) (.done [.num 0])

def scale := ensure (.readable (.arg 0)) <|
  .branch (.hasScale (.arg 0)) (.done [.scale (.arg 0)]) (.done [.num 28])

def depositFee : Program :=
  .invoke 1257 136 1 [.arg 1] <|
  .invoke 1265 1401 1 [.arg 0,.result 1257 0] <|
  ensure (.eq (.result 1265 0) (.arg 0)) <|
  .invoke 1290 1304 1 [.arg 0,.field 50,.result 1257 0] <|
  .done [.result 1290 0]

def charge := Program.done [.rounded (.arg 0) (.arg 1) (.num 10000) (.arg 2)]
def floorAt := Program.done [.floor (.arg 0) (.arg 1)]
def gap := Program.done [.dist (.mul (.num 10000) (.arg 0)) (.mul (.arg 2) (.arg 1))]
def units := Program.done [.arg 0]
def sum (x y z : Expr) := Expr.add (.add x y) z

def intSum (x y z : Expr) := Expr.intAdd (.intAdd x y) z

def largest : Program :=
  let total := intSum (.arg 0) (.arg 1) (.arg 2)
  .invoke 1944 3132 1 [.arg 0,total,.field 63] <|
  .invoke 1959 3132 1 [.arg 1,total,.field 64] <|
  .invoke 1981 3132 1 [.arg 2,total,.field 65] <|
  .done [.maximum (.maximum (.result 1944 0) (.result 1959 0)) (.result 1981 0)]

def leg : Program :=
  let gross := Expr.rounded (.arg 0) (.arg 1) (.arg 2) (.arg 3)
  .invoke 2798 1304 1 [gross,.arg 4,.arg 3] <|
  .done [.sub gross (.result 2798 0),.result 2798 0]

def redemption : Program :=
  .invoke 2842 26 1 [] <|
  ensure (.lt (.num 0) (.field 2)) <|
  ensure (.lt (.num 0) (.arg 0)) <|
  ensure (.le (.arg 0) (.field 2)) <|
  .invoke 2891 136 1 [.field 22] <|
  .invoke 2902 1401 1 [.arg 0,.result 2891 0] <|
  ensure (.eq (.result 2902 0) (.arg 0)) <|
  .invoke 2934 136 1 [.field 24] <|
  .invoke 2956 2750 2 [.field 27,.arg 0,.field 2,.result 2934 0,.field 62] <|
  .invoke 2979 136 1 [.field 25] <|
  .invoke 3001 2750 2 [.field 28,.arg 0,.field 2,.result 2979 0,.field 62] <|
  .invoke 3024 136 1 [.field 26] <|
  .invoke 3046 2750 2 [.field 29,.arg 0,.field 2,.result 3024 0,.field 62] <|
  .done [.result 2956 0,.result 3001 0,.result 3046 0,.result 2956 1,.result 3001 1,.result 3046 1]

def finish (a b c : Expr) : Program :=
  .invoke 2438 136 1 [.field 22] <|
  .invoke 2452 1401 1 [sum a b c,.result 2438 0] <|
  .done [.result 2452 0,.result 2110 0,.result 2131 0,.result 2152 0]

def target (a b c : Expr) : Program :=
  let x := Expr.result 2253 0
  let y := Expr.result 2272 0
  let z := Expr.result 2291 0
  let u := x.intAdd (.result 2314 0)
  let v := y.intAdd (.result 2335 0)
  let w := z.intAdd (.result 2356 0)
  let before := intSum x y z
  let after := intSum u v w
  let dist := Expr.result 2385 0
  let ok := finish a b c
  .invoke 2253 3232 1 [.field 27] <|
  .invoke 2272 3232 1 [.field 28] <|
  .invoke 2291 3232 1 [.field 29] <|
  .invoke 2314 3232 1 [a] <|
  .invoke 2335 3232 1 [b] <|
  .invoke 2356 3232 1 [c] <|
  .invoke 2385 1909 1 [u,v,w] <|
  .branch (.intLe dist (.mul (.field 66) after)) ok <|
  .branch (.intEq before (.num 0)) .abort <|
  .invoke 2518 1909 1 [x,y,z] <|
  ensure (.intLe (.mul dist before) (.mul (.result 2518 0) after)) ok

def mint : Program :=
  let a := Expr.sub (.arg 0) (.result 2110 0)
  let b := Expr.sub (.arg 1) (.result 2131 0)
  let c := Expr.sub (.arg 2) (.result 2152 0)
  let old := sum (.field 27) (.field 28) (.field 29)
  let cap := Expr.num N3x.cap
  .invoke 2063 26 1 [] <|
  ensure (.le (.num 0) (.arg 0)) <|
  ensure (.le (.num 0) (.arg 1)) <|
  ensure (.le (.num 0) (.arg 2)) <|
  .invoke 2110 1241 1 [.arg 0,.field 24] <|
  .invoke 2131 1241 1 [.arg 1,.field 25] <|
  .invoke 2152 1241 1 [.arg 2,.field 26] <|
  ensure (.le (.arg 0) cap) <|
  ensure (.le (.arg 1) cap) <|
  ensure (.le (.arg 2) cap) <|
  ensure (.le (.add (.add (.add old a) b) c) cap) <|
  target a b c

def quoteMint := Program.invoke 2678 2038 4 [.arg 0,.arg 1,.arg 2] (.done [.result 2678 0])
def quoteRedeem := Program.invoke 2701 2821 6 [.arg 0]
  (.done [sum (.result 2701 0) (.result 2701 1) (.result 2701 2)])
def quoteAssets := Program.invoke 2734 2821 6 [.arg 0] (.done [.result 2734 0,.result 2734 1,.result 2734 2])

def program : Nat → Program
  | 26 => initialized
  | 136 => scale
  | 1241 => depositFee
  | 1304 => charge
  | 1401 => floorAt
  | 1909 => largest
  | 2038 => mint
  | 2664 => quoteMint
  | 2690 => quoteRedeem
  | 2724 => quoteAssets
  | 2750 => leg
  | 2821 => redemption
  | 3132 => gap
  | 3232 => units
  | _ => .abort

def check (file : CodeImage.File) :=
  functions.all fun f => decide (extract file f.root = some (program f.root))

def Verified (file : CodeImage.File) :=
  ∀ pc, (shape pc).isSome = true → extract file pc = some (program pc)

def scan (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeRecipes.hub → Verified x.file

theorem verified {files : List Loaded} (ok : files.all scan = true) : All files := by
  intro x mem owner pc found
  have test : check x.file = true := by simpa [scan,owner] using List.all_eq_true.mp ok x mem
  obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp found
  have same : f.root = pc := by unfold shape at hit; simpa using List.find?_some hit
  rw [← same]
  exact of_decide_eq_true (List.all_eq_true.mp test f (List.mem_of_find?_eq_some hit))

end SoraSwap.CodeQuoteTable

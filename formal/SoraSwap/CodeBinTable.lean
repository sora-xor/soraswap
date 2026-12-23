/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinMachine
import SoraSwap.CodeRouteBundle

/-!
Exact comparison targets for the fee guard and all direction classes.
The separate price check discharges the price instruction in this
program. The router bundle supplies the typed asset state paths, the
scale helper and the rest of the numeric and error literals.
-/
namespace SoraSwap.CodeBinTable
open CodeBinMachine
open CodeQuoteIR (Expr)
open CodeImage (File)
open CodePolicy (Loaded)
open CodeRouteRecord (callable)

def guardFee : Program :=
  .branch (.intLe (.num 0) (.arg 0))
    (.branch (.lt (.arg 0) (.num 1000000)) (.done (.num 0)) (.abort 2)) (.abort 2)

def rate : Expr :=
  .rounded (.sub (.num 1000000) (.arg 3)) (.num unit) (.num 1000000) (.num 28)

def convert (base : Bool) (gross : Expr) : Expr :=
  let net := Expr.rounded gross rate (.num unit) (.num 28)
  if base then .rounded net (.result 815 0) (.num unit) (.result 794 0)
  else .rounded net (.num unit) (.result 815 0) (.result 794 0)

def bounded (base : Bool) (available gross : Expr) : Program :=
  let out := convert base gross
  .branch (.lt out available) (.done out) (.done available)

def calculation (base : Bool) : Program :=
  let supply := Expr.arg (if base then 0 else 1)
  let demand := Expr.arg (if base then 1 else 0)
  let floorOut := Expr.arg (if base then 8 else 7)
  let available := Expr.floor (.sub demand floorOut) (.result 794 0)
  let room := Expr.floor (.sub (.arg 9) supply) (.result 768 0)
  let offer := bounded base available (.arg 2)
  .branch (.le demand floorOut) (.done (.num 0))
    (.branch (.lt (.num 0) (.arg 9))
      (.branch (.le (.arg 9) supply) (.done (.num 0))
        (.branch (.lt room (.arg 2)) (bounded base available room) offer)) offer)

def valid (base : Bool) : Program :=
  .invoke 768 116 (.field (if base then 14 else 15))
    (.invoke 794 116 (.field (if base then 15 else 14))
      (.branch (.eq (.floor (.arg 2) (.result 768 0)) (.arg 2))
        (.price (.invoke 1027 77 (.arg 3) (calculation base))) (.abort 3)))

def program (side : Side) : Program :=
  .branch (.lt (.num 0) (.arg 2))
    (match side with
     | .invalid => .abort 5
     | .base => valid true
     | .quoteSide => valid false) (.abort 3)

def sides := [Side.invalid,.base,.quoteSide]

def body (f : File) :=
  sides.all (fun d => decide (extract f entry d = some (program d))) &&
    decide (extract f fee .invalid = some guardFee)

def params : List NoritoChecksum.Bytes := [[5,2],[5,2],[5,2],[5,0],[5,0],[5,0],[5,0],[5,2],[5,2],[5,2]]

def signatures (f : File) :=
  callable f entry params [[5,2]] && callable f fee [[5,0]] [[6]]

def check (f : File) :=
  signatures f && body f &&
    decide (CodeQuoteLiterals.numeric f 7 ⟨.integer,1000000,0⟩ ∧
      CodeQuoteLiterals.numeric f 40 ⟨.decimal,1000000,0⟩)

def named (x : Loaded) :=
  x.directory.any fun r => r.method == "quote_bin" && r.address == 4*entry.root && r.mask == 0

def scan (x : Loaded) := x.file.owner != CodeSwap.owner || (named x && check x.file)

structure Verified (f : File) : Prop where
  abi : signatures f = true
  programAt : ∀ d, extract f entry d = some (program d)
  guardAt : extract f fee .invalid = some guardFee
  bound : CodeQuoteLiterals.numeric f 7 ⟨.integer,1000000,0⟩
  divisor : CodeQuoteLiterals.numeric f 40 ⟨.decimal,1000000,0⟩

theorem verified {f : File} (ok : check f = true) : Verified f := by
  simp only [check,body,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,fun d => ok.1.2.1 d (by cases d <;> decide),
    ok.1.2.2,ok.2.1,ok.2.2⟩

theorem header {x : Loaded} (ok : named x = true) :
    ("quote_bin",2752) ∈ CodeHeader.entries (CodeImage.header x.file) ∧
    ∀ id ∈ CodeImage.subjects, ¬ CodeFlow.Possible (CodeImage.text x.file) 688 id := by
  simp only [named,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨r,mem,⟨name,address⟩,mask⟩ := ok
  have h := x.proof.all r mem
  unfold CodeImage.Complete at h
  rw [name,address,mask] at h
  refine ⟨h.1,fun id hit => ?_⟩
  change ¬ CodeFlow.Possible _ (4 * entry.root / 4) _
  rw [h.2.2.2.1 id hit]
  simp [CodeImage.subjects] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end SoraSwap.CodeBinTable

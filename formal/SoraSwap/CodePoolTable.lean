/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolFrame

/-!
Exact pool programs. Zero and one are integer literals 0 and 9.
The asset-selected entry allows a partial spend, whereas the two
direction-specific methods require a full spend. Every swap uses
the host caller as both trader and recipient.
-/
namespace SoraSwap.CodePoolTable
open CodeImage (File text)
open CodeQuoteIR (Expr Shape)
open CodePoolABI (view plan direction)
open CodePoolMachine (Program extract move account swap base)
open CodePoolABI (typed)
open CodeC10Literals (callable numeric)

inductive Method where
  | quoteView | selected | base | quoteSide | execution
  deriving DecidableEq, Repr

def methods := [Method.quoteView,.selected,.base,.quoteSide,.execution]

def Method.shape : Method → Shape
  | .quoteView => view
  | .selected => swap
  | .base => CodePoolMachine.base
  | .quoteSide => CodePoolMachine.quote
  | .execution => account

def Method.name : Method → String
  | .quoteView => "quote_exact_in"
  | .selected => "swap_exact_in"
  | .base => "swap_exact_in_base"
  | .quoteSide => "swap_exact_in_quote"
  | .execution => "execution_account"

def Method.writer : Method → Bool
  | .quoteView | .execution => false
  | _ => true

def query (full : Nat) : Program :=
  .invoke 4969 7134 [.arg 0,.arg 2,.num full,.arg 1] (.done [.result 4969 1])

def request : Program :=
  let q := Program.branch (.intEq (.arg 3) (.num 1)) (query 1) (query 0)
  .branch (.intEq (.arg 1) (.num 0)) q (.branch (.intEq (.arg 1) (.num 1)) q (.abort 28))

def writer (pc index full side : Nat) : Program :=
  .invoke pc 6758 [.field 0,.field 0,.arg index,.arg (index+1),.num full,.num side]
    (.done [.result pc 0])

def selected (side : Nat) : Program :=
  let send := writer 7040 1 0 side
  .branch (.intEq (.num side) (.num 0)) (.branch (.eq (.field 60) (.arg 0)) send (.abort 28)) send

def program : Method → Program
  | .quoteView => request
  | .selected => .branch (.eq (.field 58) (.arg 0)) (selected 1) (selected 0)
  | .base => writer 7085 0 1 1
  | .quoteSide => writer 7122 0 1 0
  | .execution => .done [.field 1]

def transfer : Program :=
  .branch (.lt (.num 0) (.arg 3))
    (.branch (.eq (.arg 1) (.arg 0)) (.abort 44)
      (.send 4310 (.arg 0) (.arg 1) (.arg 2) (.arg 3) (.done [.num 0])))
    (.done [.num 0])

def pair (input output : Nat) : Program :=
  .invoke 6919 4257 [.arg 0,.field 15,.field input,.result 6790 0]
    (.invoke 6936 4257 [.field 15,.arg 1,.field output,.result 6790 1]
      (.done [.result 6790 1]))

def selectOutput (input : Nat) : Program :=
  .branch (.intEq (.arg 5) (.num 1)) (pair input 60) (pair input 58)

def settle : Program :=
  .invoke 6790 7134 [.arg 2,.arg 3,.arg 4,.arg 5]
    (.fills (.result 6790 2)
      (.branch (.intEq (.arg 5) (.num 1)) (selectOutput 58) (selectOutput 60)))

def fields : List CodeData.Field := [
  ⟨15,"VaultAccount",none,16,.account⟩,⟨58,"BaseAsset",none,59,.asset⟩,
  ⟨60,"QuoteAsset",none,59,.asset⟩]

def numbers : List (Nat × NumericScalar.Scalar) :=
  [(0,⟨.integer,0,0⟩),(9,⟨.integer,1,0⟩),(37,⟨.quantity,0,0⟩)]

def signatures (f : File) :=
  CodePoolABI.planSignature f && CodePoolABI.viewSignature f && CodePoolABI.directionSignature f &&
    callable f swap [[5,8],[5,2],[5,2]] [[5,2]] &&
    callable f base [[5,2],[5,2]] [[5,2]] &&
    callable f CodePoolMachine.quote [[5,2],[5,2]] [[5,2]] &&
    callable f account [] [[5,7]] && callable f move [[5,7],[5,7],[5,8],[5,2]] [[6]]

def block (f : File) (pc : Nat) (ws : List Nat) :=
  (List.range ws.length).map (fun n => CodeFlow.fetch (text f) (pc+n)) == ws

/-- Inputs to equality and the scoped transfer must pass through the
    publishing host in order before the consuming operation. -/
def publication (f : File) :=
  block f 4275 [0x20560000,0x600000e0,0x205a8000,0x2055c000,0x600000e0,0x6000005f] &&
  block f 6997 [0x20560000,0x600000e0,0x205a8000,0x20518000,0x600000e0,0x6000005f] &&
  block f 7016 [0x20560000,0x600000e0,0x205a8000,0x20514000,0x600000e0,0x6000005f] &&
  block f 4295 [0x600000e0,0x207a8000,0x2052c000,0x600000e0,0x205a8000,0x20530000,
    0x600000e0,0x20628000,0x20534000,0x600000e0,0x206a8000,0x20538000,
    0x600000e0,0x20728000,0x2053c000,0x6000002c]

def check (f : File) :=
  signatures f && publication f && fields.all (fun a => decide (typed f a)) &&
    numbers.all (fun n => decide (numeric f n.1 n.2)) &&
    methods.all (fun m => decide (extract f m.shape = some (program m))) &&
    decide (extract f move = some transfer ∧ extract f direction = some settle ∧
      CodePoolFrame.extract f = some CodePoolFrame.expected)

structure Verified (f : File) : Prop where
  abi : signatures f = true
  publishes : publication f = true
  paths : ∀ a ∈ fields, typed f a
  literals : ∀ n ∈ numbers, numeric f n.1 n.2
  publicAt : ∀ m, extract f m.shape = some (program m)
  helper : extract f move = some transfer
  internal : extract f direction = some settle
  finalBlock : CodePoolFrame.extract f = some CodePoolFrame.expected

theorem verified {f : File} (ok : check f = true) : Verified f := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨abi,pub⟩,path⟩,nums⟩,methodsOK⟩,moves,swapPlan,finalBlock⟩ := ok
  exact ⟨abi,pub,path,nums,fun m => methodsOK m (by cases m <;> decide),moves,swapPlan,finalBlock⟩

end SoraSwap.CodePoolTable

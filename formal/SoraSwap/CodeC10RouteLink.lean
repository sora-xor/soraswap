/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RouteEval
import SoraSwap.CodeC10Chain

/-! The quote and both swaps use the same image and the same child table
as the checked call-chain result. The pool's reply remains arbitrary. -/
namespace SoraSwap.CodeC10RouteLink
open CodeC10Policy (Loaded)
open CodeC10TargetRows (Call)
open CodeC10Dispatch (Table rows)
open CodeC10RouteTable (owner)
open CodeC10RouteEval (pc descriptor stage spec)
open CodeRoutePrograms (side)
open CodeRouteTable (Method)
open CodeC10Image (File Root)
open AssetAccess (Entry)

def method (direct base : Bool) :=
  if direct then "quote_exact_in"
  else if base then "swap_exact_in_base" else "swap_exact_in_quote"

def Target (c : Call) (direct base : Bool) :=
  c.site.pc = pc direct base ∧ c.index = descriptor direct base ∧
  c.site.name = "dlmm.dlmm_pool." ++ method direct base ∧ c.method = method direct base ∧
  c.argReg = 4 ∧ c.inputs = (if direct then 40 else 38) ∧
  c.frame = (if direct then 104 else 128) ∧ c.outputs = 3

instance (c : Call) (d b : Bool) : Decidable (Target c d b) := by unfold Target; infer_instance

def covers (files : List Loaded) (table : Table) :=
  ((rows files).zip table).all fun row => row.1.1.owner != owner ||
    [true,false].all fun d => [true,false].all fun b =>
      row.2.any fun c => decide (Target c d b)

structure Connected (files : List Loaded) (table : Table) (x : Loaded) : Prop where
  code : CodeC10RouteTable.Verified x.file
  roots : ∀ m ∈ CodeRouteTable.methods, CodeC10RouteTable.member x m = true
  children : ∀ d b, ∃ cs, ((x.file,x.directory),cs) ∈ (rows files).zip table ∧
    ∃ c ∈ cs, Target c d b ∧ ∃ y ∈ files, ∃ t, CodeC10Chain.Destination x c y t ∧
      y.file.owner = "dlmm.dlmm_pool" ∧ t.method = method d b

def All (files : List Loaded) (table : Table) :=
  ∀ x ∈ files, x.file.owner = owner → Connected files table x

variable {files : List Loaded} {table : Table} {bundle : List Entry} {x : Loaded}

theorem checked (ok : CodeC10Dispatch.Verified files bundle table)
    (code : CodeC10RouteTable.All files) (same : covers files table = true) : All files table := by
  intro router mem name
  obtain ⟨program,roots⟩ := code router mem name
  refine ⟨program,roots,?_⟩
  intro d b
  have hit : (router.file,router.directory) ∈ rows files := List.mem_map_of_mem mem
  obtain ⟨cs,row⟩ := CodeC10Dispatch.indexed ok.targets hit
  have checked := List.all_eq_true.mp same _ row
  have all : [true,false].all (fun i => [true,false].all fun j =>
      cs.any fun c => decide (Target c i j)) = true := by simpa [name] using checked
  have present (a : Bool) : a ∈ [true,false] := by cases a <;> simp
  obtain ⟨c,listed,yes⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all d (present d)) b (present b))
  have target := of_decide_eq_true yes
  obtain ⟨_,inside,_,bound,_⟩ := (CodeC10Dispatch.lookup ok.targets row).exact c listed
  obtain ⟨pool,found,rfl⟩ := List.mem_map.mp inside
  obtain ⟨t,dest⟩ := CodeC10Chain.destination (x := router) (y := pool) bound
  refine ⟨cs,row,c,listed,target,pool,found,t,dest,?_,dest.method.trans target.2.2.2.1⟩
  have label := bound.2.2.2.symm.trans target.2.2.1
  rw [target.2.2.2.1] at label
  change pool.file.owner ++ "." ++ method d b = "dlmm.dlmm_pool" ++ "." ++ method d b at label
  exact (String.append_left_inj _).mp ((String.append_left_inj _).mp label)

theorem result (ok : Connected files table x) (e : CodeQuoteEval.Inputs)
    (answer : CodeRouteEval.Answer) (depth : Nat) (m : Method) (q : Nat) (dir : Int) (limit : Nat) :
    stage x.file e answer depth m q dir limit =
      spec e answer (decide (m = .direct)) q (side m dir) limit :=
  CodeC10RouteEval.refinement ok.code m dir

end SoraSwap.CodeC10RouteLink

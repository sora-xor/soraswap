/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeTables

/-!
A reviewed list of the *word sources* at the start of each nested-call
setup. These are register numbers and frame-relative byte offsets in the
current build. No meaning or secrecy level is inferred for the words.
-/
namespace SoraSwap.CodeDisclosure
open CodeImage (File)
open CodeRegisters (Algebra Bank Expr Store prepare symbolic eval)
open CodeOperands (Shape Matches)

inductive Source where
  | reg (i : Nat)
  | frame (offset : Nat)
  | indirect (offset : Nat)
  | number (value : Nat)
  | literal (index : Nat)

def expression : Source → Expr
  | .reg i => .external i
  | .frame n => .load .frame n
  | .indirect n => .load (.add .frame (.number n)) 0
  | .number n => .number n
  | .literal i => .literal i

structure Rule where
  key : String
  inputs : List Source

def rule (parent child : String) : Option Rule :=
  match parent, child with
  | "dlmm.dlmm_router", "dlmm.dlmm_pool.execution_account" => some ⟨"PoolContract",[]⟩
  | "dlmm.dlmm_router", "dlmm.dlmm_pool.quote_exact_in" =>
    some ⟨"PoolContract",[.reg 24,.reg 23,.reg 9,.number 1]⟩
  | "dlmm.dlmm_router", "dlmm.dlmm_pool.swap_exact_in_base"
  | "dlmm.dlmm_router", "dlmm.dlmm_pool.swap_exact_in_quote" =>
    some ⟨"PoolContract",[.reg 24,.reg 9]⟩
  | "launchpad.liquidity_executor", "dlmm.dlmm_pool.execution_account" => some ⟨"PoolContract",[]⟩
  | "launchpad.liquidity_executor", "dlmm.dlmm_pool.seed_launchpad_liquidity" =>
    some ⟨"PoolContract",[.reg 24,.reg 23]⟩
  | "launchpad.sale_factory", "launchpad.liquidity_executor.execution_account"
  | "launchpad.sale_factory", "launchpad.liquidity_executor.executor_config" =>
    some ⟨"SeedExecutorContract",[]⟩
  | "launchpad.sale_factory", "launchpad.liquidity_executor.seed_liquidity" =>
    some ⟨"SeedExecutorContract",[.frame 32,.reg 9]⟩
  | "dlmm_hooks.hook_manager", "dlmm.dlmm_router.execution_account"
  | "dlmm_hooks.hook_manager", "dlmm.dlmm_router.router_config" =>
    some ⟨"HookManagerRouterContract",[]⟩
  | "dlmm_hooks.hook_manager", "dlmm.dlmm_router.quote_direct" =>
    some ⟨"HookManagerRouterContract",[.indirect 152,.indirect 160,.literal 26]⟩
  | "dlmm_hooks.hook_manager", "dlmm.dlmm_router.route_exact_in_base"
  | "dlmm_hooks.hook_manager", "dlmm.dlmm_router.route_exact_in_quote" =>
    some ⟨"HookManagerRouterContract",[.indirect 152,.indirect 216]⟩
  | _, _ => none

/-- Pin the incoming word boundary to the receiver-key load. No second
    state read or value decode can occur in this preparation. -/
def Opening (f : File) (pc n : Nat) (x : Shape) :=
  let actions := (CodePassage.previous pc n).reverse.map (CodeRegisters.action f)
  n ≤ pc ∧ actions.take 5 = [some (.literal 10 x.key),some .read,some (.copy 11 10),
    some (.literal 10 x.schema),some .unpack] ∧
    some .read ∉ actions.drop 5 ∧ some .unpack ∉ actions.drop 5

instance (f : File) (pc n : Nat) (x : Shape) : Decidable (Opening f pc n x) := by
  unfold Opening; infer_instance

def check (f : File) (key child : String) (pc n : Nat) :=
  (rule f.owner child).any fun r => r.key == key &&
    (prepare f symbolic pc n).any fun b =>
      decide (b.stores.map Store.value = r.inputs.map expression)

variable {α : Type} {x : Shape} {f : File} {pc n : Nat} {key child : String}

def values (r : Rule) (a : Algebra α) := r.inputs.map fun src => eval a (expression src)

structure Prepared (r : Rule) (x : Shape) (a : Algebra α) (b : Bank α) : Prop where
  operands : Matches a x b
  arguments : b.stores.map Store.value = values r a

def Reviewed (f : File) (key child : String) (pc n : Nat) (x : Shape) :=
  ∃ r, rule f.owner child = some r ∧ r.key = key ∧
    ∀ (α : Type) (a : Algebra α), ∃ b, prepare f a pc n = some b ∧ Prepared r x a b

theorem reviewed (setup : CodeOperands.check f pc n x = true)
    (seen : check f key child pc n = true) : Reviewed f key child pc n x := by
  obtain ⟨_,_,b,run,matchB⟩ := CodeOperands.derived setup symbolic
  cases h : rule f.owner child with
  | none => simp [check,h] at seen
  | some r =>
    simp [check,h,run] at seen
    refine ⟨r,h,seen.1,?_⟩
    intro β a
    refine ⟨_,CodeRegisters.prepared a run,CodeOperands.consistent a matchB,?_⟩
    have same := congrArg (List.map (eval a)) seen.2
    simpa only [CodeRegisters.interpret,values,List.map_map,Function.comp_def] using same

/-- Only the listed incoming register and stack values must agree.
    Fixed inputs are the decoded address, the literal operands, and
    the primitive values used in the call frame. -/
structure Agree (r : Rule) (x : Shape) (a b : Algebra α) : Prop where
  receiver : CodeOperands.src a x = CodeOperands.src b x
  binding : a.literal x.binding = b.literal x.binding
  table : CodeOperands.args a x = CodeOperands.args b x
  result : CodeOperands.dest a x = CodeOperands.dest b x
  numbers : a.number = b.number
  words : ∀ i ∈ r.inputs, eval a (expression i) = eval b (expression i)

def observe (s : Bank α) :=
  (s.reg 10,s.reg 11,s.reg 12,s.reg 13,s.reg 14,s.reg 15,s.alloc,
    s.stores.map (fun w => (w.base,w.offset)),s.stores.map Store.value)

theorem equal {r : Rule} {a b : Algebra α} {u v : Bank α}
    (shared : Agree r x a b) (left : Prepared r x a u) (right : Prepared r x b v) :
    observe u = observe v := by
  obtain ⟨l0,l1,l2,l3,l4,l5,la,ls⟩ := left.operands
  obtain ⟨r0,r1,r2,r3,r4,r5,ra,rs⟩ := right.operands
  have words : values r a = values r b := List.map_congr_left shared.words
  simp only [observe,l0,l1,l2,l3,l4,l5,la,ls,r0,r1,r2,r3,r4,r5,ra,rs,
    left.arguments,right.arguments,words,CodeOperands.Stores,shared.receiver,shared.binding,
    shared.table,shared.result,shared.numbers]

theorem noninterference (h : Reviewed f key child pc n x) {a b : Algebra α}
    {r : Rule} (selected : rule f.owner child = some r) (shared : Agree r x a b) :
    (prepare f a pc n).map observe = (prepare f b pc n).map observe := by
  obtain ⟨q,ruleQ,_,all⟩ := h
  have eq := Option.some.inj (selected.symm.trans ruleQ)
  subst q
  obtain ⟨_,hu,left⟩ := all _ a
  obtain ⟨_,hv,right⟩ := all _ b
  rw [hu,hv,Option.map_some,Option.map_some,equal shared left right]

/-- Couple the information-flow result to the words read back from an
    arbitrary opening table. No word can be inherited from that table. -/
def Protected (f : File) (key child : String) (pc n : Nat) (x : Shape) :=
  ∃ r, rule f.owner child = some r ∧ r.key = key ∧
    (∀ (α : Type) (a : Algebra α), ∃ b, prepare f a pc n = some b ∧
      Prepared r x a b ∧ CodeTables.Layout a x b ∧
      ∀ [DecidableEq α] (t : CodeTables.Table α), CodeTables.Projection x b t ∧
        (List.range x.inputs).map (fun i => CodeTables.replay t b.stores (b.reg 12) (8*i)) =
          values r a) ∧
    ∀ (α : Type) (a b : Algebra α), Agree r x a b →
      (prepare f a pc n).map observe = (prepare f b pc n).map observe

theorem protectedCall (ok : Reviewed f key child pc n x) : Protected f key child pc n x := by
  obtain ⟨r,selected,slot,all⟩ := ok
  refine ⟨r,selected,slot,?_,fun _ _ _ shared =>
    noninterference ⟨r,selected,slot,all⟩ selected shared⟩
  intro β a
  obtain ⟨b,prepared,h⟩ := all β a
  have layout := CodeTables.layout h.operands
  refine ⟨b,prepared,h,layout,?_⟩
  intro _ t
  have reads := CodeTables.projection layout t
  exact ⟨reads,reads.values.trans h.arguments⟩

end SoraSwap.CodeDisclosure

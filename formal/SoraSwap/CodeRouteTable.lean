/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteMachine
import SoraSwap.CodeRouteRecordABI
import SoraSwap.CodeSwap

/-!
Identify the complete extracted router programs, including the direction
tests in both arms of the short-circuit check, and bind their numeric
literals, state, public roots, callable frames and child targets.
-/
namespace SoraSwap.CodeRouteTable
open CodeRouteMachine
open CodeQuoteIR (Expr Shape)
open CodeImage (File Root)
open CodePolicy (Loaded)
open CodeTargets (Hash Directory resolve)

inductive Method where
  | direct | base | quoteSide | swap
  deriving DecidableEq, Repr

def Method.name : Method → String
  | .direct => "quote_direct"
  | .base => "route_exact_in_base"
  | .quoteSide => "route_exact_in_quote"
  | .swap => "route_swap"

def Method.pc : Method → Nat
  | .direct => 1209
  | .base => 1444
  | .quoteSide => 1467
  | .swap => 1490

def Method.root (m : Method) : Root :=
  ⟨m.name,4*m.pc,if m = .direct then 16 else 17⟩

def methods := [Method.direct,.base,.quoteSide,.swap]

def scale : Program :=
  .branch (.readable (.arg 0))
    (.branch (.hasScale (.arg 0)) (.done (.scale (.arg 0))) (.done (.num 28))) .abort

def checkScale (asset : Nat) : Program :=
  .invoke 2169 116 [.field asset]
    (.branch (.eq (.floor (.arg 0) (.result 2169 0)) (.arg 0)) (.done (.num 0)) .abort)

def direction := Expr.intEq (.arg 1) (.num 1)

def validate : Program :=
  let test := Program.branch direction (checkScale 14) (checkScale 15)
  .branch (.intEq (.field 12) (.num 0))
    (.branch (.lt (.num 0) (.arg 0))
      (.branch (.intEq (.arg 1) (.num 0)) test (.branch direction test .abort)) .abort) .abort

def leg (base : Bool) : Program :=
  let pc := CodeSwap.swap base
  let paid := Expr.result pc 0
  .transfer (CodeSwap.debit base).pc (.field 0) (.field 16) (.field (if base then 14 else 15)) (.arg 0)
    (.pool pc (if base then 50 else 52) (.field 18) [.arg 0,.arg 2]
      (.transfer (CodeSwap.credit base).pc (.field 16) (.field 0) (.field (if base then 15 else 14)) paid
        (.invoke (if base then 1645 else 1752) 1269 [.field 0,.arg 1,.arg 0,paid,.arg 2]
          (.done paid))))

def route : Program :=
  .invoke 1536 2101 [.arg 0,.arg 1] (.branch direction (leg true) (leg false))

def direct : Program :=
  .invoke 1230 2101 [.arg 0,.arg 1]
    (.pool 1252 46 (.field 18) [.arg 0,.arg 1,.arg 2,.num 1] (.done (.result 1252 0)))

def wrap (pc : Nat) (dir minimum : Expr) : Program :=
  .invoke pc 1513 [.arg 0,dir,minimum] (.done (.result pc 0))

def program : Nat → Program
  | 116 => scale
  | 1209 => direct
  | 1444 => wrap 1458 (.num 1) (.arg 1)
  | 1467 => wrap 1481 (.num 0) (.arg 1)
  | 1490 => wrap 1504 (.arg 1) (.arg 2)
  | 1513 => route
  | 2101 => validate
  | _ => .abort

def fields : List (Nat × String × Nat × Nat) := [
  (12,"RouterPaused",5,0),(14,"BaseAsset",13,8),(15,"QuoteAsset",13,8),
  (16,"RouterContractAccount",1,7),(18,"PoolContract",17,6)]

def numbers : List (Nat × NumericScalar.Scalar) := [
  (6,⟨.integer,0,0⟩),(8,⟨.integer,28,0⟩),(9,⟨.integer,1,0⟩),
  (29,⟨.quantity,0,0⟩),(36,⟨.decimal,1,0⟩)]

def typed (f : File) (a : Nat × String × Nat × Nat) :=
  CodeBinding.stateKey f a.1 = some a.2.1 ∧ schema a.1 = some a.2.2.1 ∧
    CodeOrigin.schema f a.2.2.1 a.2.2.2

instance (f : File) (a : Nat × String × Nat × Nat) : Decidable (typed f a) := by
  unfold typed; infer_instance

def abi (f : File) (a : Shape) :=
  match a.root with
  | 116 => CodeRouteRecord.callable f a [[5,8]] [[5,0]]
  | 2101 => CodeRouteRecord.callable f a [[5,2],[5,0]] [[6]]
  | 1444 | 1467 => CodeRouteRecord.callable f a [[5,2],[5,2]] [[5,2]]
  | 1209 | 1490 | 1513 => CodeRouteRecord.callable f a [[5,2],[5,0],[5,2]] [[5,2]]
  | _ => false

def check (f : File) :=
  fields.all (fun a => decide (typed f a)) &&
  numbers.all (fun p => decide (CodeQuoteLiterals.numeric f p.1 p.2)) &&
  CodeRouteRecord.recordABI f &&
  functions.all fun a => abi f a && decide (extract f a.root = some (program a.root))

def target := "dlmm.dlmm_pool.quote_exact_in"

def member (x : Loaded) (m : Method) :=
  x.directory.any fun r => r.method == m.name && r.address == m.root.address && r.mask == m.root.mask

def linked (dir : Directory) (x : Loaded) (pc binding inputs offset : Nat) (name : String) :=
  CodeSwap.host x pc 0xa9 && (dir x.file).any fun y =>
    y.group.calls.all fun c => c.site.pc != pc ||
      (c.site.name == name && c.shape.key == 18 && c.shape.schema == 17 &&
       c.shape.binding == binding && c.shape.inputs == inputs && c.shape.offset == offset &&
       c.shape.outputs == 1)

theorem linked_target {files : List Loaded} {hash : Hash} {dir : Directory}
    {bundle : List AssetAccess.Entry} {rs : CodePhysical.Index} {counts : List Nat}
    {x : Loaded} {pc binding inputs offset : Nat} {name : String}
    (physical : CodePhysical.Result files bundle hash dir rs counts)
    (mem : x ∈ files) (ok : linked dir x pc binding inputs offset name = true) :
    resolve hash dir x.file pc = some name := by
  simp only [linked,Bool.and_eq_true] at ok
  obtain ⟨host,h⟩ := ok
  simp [CodeSwap.host] at host
  obtain ⟨y,c,link,member,loc,_⟩ := physical.calls x mem pc ⟨host.1,host.2,by decide⟩
  rw [link.selected,Option.any_some] at h
  have claim := List.all_eq_true.mp h c member
  simp [loc] at claim
  simpa only [loc,claim.1.1.1.1.1.1] using CodeTargets.resolved link member

def scan (dir : Directory) (x : Loaded) :=
  x.file.owner != CodeSwap.owner ||
    check x.file && methods.all (member x) &&
    linked dir x 1252 46 4 104 target

structure Verified (f : File) : Prop where
  paths : ∀ a ∈ fields, typed f a
  values : ∀ p ∈ numbers, CodeQuoteLiterals.numeric f p.1 p.2
  record : CodeRouteRecord.recordABI f = true
  programs : ∀ a ∈ functions, abi f a = true ∧ extract f a.root = some (program a.root)

structure Checked (x : Loaded) (hash : Hash) (dir : Directory) : Prop extends Verified x.file where
  router : x.file.owner = CodeSwap.owner
  roots : ∀ m : Method, member x m = true
  quoteTarget : resolve hash dir x.file 1252 = some target
  swaps : ∀ base, CodeSwap.Route x hash dir base

def All (files : List Loaded) (hash : Hash) (dir : Directory) :=
  (∃ x ∈ files, x.file.owner = CodeSwap.owner) ∧
  ∀ x ∈ files, x.file.owner = CodeSwap.owner → Checked x hash dir

theorem verified {files : List Loaded} {hash : Hash} {dir : Directory}
    {bundle : List AssetAccess.Entry} {rs : CodePhysical.Index} {counts : List Nat}
    (physical : CodePhysical.Result files bundle hash dir rs counts)
    (swaps : CodeSwap.All files hash dir)
    (ok : (files.any (fun x => x.file.owner == CodeSwap.owner) &&
           files.all (scan dir)) = true) : All files hash dir := by
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,List.all_eq_true] at ok
  refine ⟨ok.1,?_⟩
  intro x mem owner
  have h := ok.2 x mem
  simp only [scan,check,owner,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩,owner,
    fun m => h.1.2 m (by cases m <;> decide +kernel),linked_target physical mem h.2,swaps _ mem owner⟩

theorem Verified.entry {f : File} (ok : Verified f) (m : Method) :
    extract f m.pc = some (program m.pc) := by
  cases m
  · exact (ok.programs ⟨1209,112,3,1⟩ (by decide +kernel)).2
  · exact (ok.programs ⟨1444,64,2,1⟩ (by decide +kernel)).2
  · exact (ok.programs ⟨1467,64,2,1⟩ (by decide +kernel)).2
  · exact (ok.programs ⟨1490,64,3,1⟩ (by decide +kernel)).2

end SoraSwap.CodeRouteTable

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteMachine
import SoraSwap.SourceValidity

/-!
A tick price supplies the entire batch independently of the proposed
source path. At every site consume one indexed instruction only if the
corresponding operand, amount and route-leg checks succeed. Different
prefixes at the same input position and exit can be merged.
-/
namespace SoraSwap.SiteTick
open AssetBinding (Function)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPath (Site Runs Code)
open AssetAlignment (alignFrom align)
open AmountRoute (Leg labels)
open SiteMachine (Step walk consume)
open Ledger (Op)

variable {n : Nat} {fs : List Function} {ρ : Resolution n} {t : Ticket}
  {ops : List (Op n)} {ls : List (Option Leg)} {ss : List Site} {i : Nat}

def tags : List (Op n) → List (Option Leg)
  | _ :: _ :: _ :: _ :: more => some .slice :: some .fund :: some .collect :: some .pay :: tags more
  | rest => List.replicate rest.length none

theorem arity (ops : List (Op n)) : (tags ops).length = ops.length := by
  induction ops using tags.induct <;> rw [tags] <;> simp_all

theorem fixed (ok : AmountRoute.check ls ops = true) : ls = tags ops := by
  induction ls,ops using AmountRoute.check.induct with
  | case1 => rfl
  | case2 rest w x y z more ih =>
    rw [AmountRoute.check,Bool.and_eq_true] at ok
    rw [tags,ih ok.2]
  | case3 => rw [AmountRoute.check] at ok <;> first | contradiction | assumption

abbrev Row (n : Nat) := Nat × Op n × Option Leg

def queue (i : Nat) : List (Op n) → List (Option Leg) → List (Row n)
  | op :: more, l :: rest => (i,op,l) :: queue (i+1) more rest
  | _,_ => []

def take (fs : List Function) (ρ : Resolution n) (t : Ticket) : Step (Row n)
  | [], _ => none
  | (i,op,l) :: rest, s =>
    if alignFrom fs ρ t i [s] [op] && (AssetBinding.bind fs s).bind AmountRoute.leg == l
    then some rest else none

theorem consumes (size : ls.length = ops.length) :
    walk (take fs ρ t) (queue i ops ls) ss = some [] ↔
      alignFrom fs ρ t i ss ops = true ∧ labels fs ss = ls := by
  induction ss generalizing ls ops i with
  | nil =>
    cases ops <;> cases ls <;> simp_all [walk,queue,alignFrom,labels]
  | cons site ss ih =>
    cases ops with
    | nil => simp [walk,queue,take,alignFrom]
    | cons op more =>
      cases ls with
      | nil => contradiction
      | cons l rest =>
        have eq := ih (ls := rest) (ops := more) (i := i+1) (Nat.succ.inj size)
        rw [walk,queue,take]
        split
        · rename_i h
          rw [Option.bind_some,eq]
          simp only [alignFrom,Bool.and_eq_true,and_true,beq_iff_eq,labels,
            List.map_cons,List.cons.injEq] at h ⊢
          grind
        · rename_i h
          simp only [alignFrom,Bool.and_eq_true,and_true,beq_iff_eq,labels,List.map_cons,
            List.cons.injEq,Option.bind_none,reduceCtorEq] at h ⊢
          grind

def accepts (fs : List Function) (ρ : Resolution n) (t : Ticket) (root : String)
    (body : Code) (ops : List (Op n)) :=
  AmountRoute.check (tags ops) ops &&
    consume (take fs ρ t) root body (queue 0 ops (tags ops))

theorem exact (root : String) (body : Code) (tick : t.signature.root = AmountRoute.root) :
    accepts fs ρ t root body ops = true ↔
      ∃ w, Runs root body w ∧ align fs ρ t w ops = true := by
  simp only [accepts,Bool.and_eq_true,SiteMachine.consume_iff,consumes (arity ops),align,
    AmountRoute.accepts,AmountConsistency.accepts,tick,ite_true,
    show AmountRoute.root ≠ AmountConsistency.root by decide +kernel,ite_false,and_true]
  constructor
  · rintro ⟨checked,w,path,aligned,pattern⟩
    exact ⟨w,path,aligned,pattern.symm ▸ checked⟩
  rintro ⟨w,path,aligned,checked⟩
  have pattern := fixed checked
  exact ⟨pattern ▸ checked,w,path,aligned,pattern⟩

end SoraSwap.SiteTick

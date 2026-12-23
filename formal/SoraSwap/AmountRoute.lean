/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountRead
import SoraSwap.Flows

/-! A paid hook iteration must use the same amount on both sides of
    each router hop. The pool quote is checked by TWAMM product replay. -/
namespace SoraSwap.AmountRoute
open AssetBinding (Binding)
open AssetPath (Site)
open Ledger (Op)

def root := "dlmm_hooks.hook_manager.native_twamm_tick"

inductive Leg where
  | slice | fund | collect | pay
  deriving DecidableEq

def leg (b : Binding) : Option Leg := do
  if b.root ≠ root then none else
    let f ← AssetFrame.locate b "amount"
    match f.name,f.expr with
    | "dlmm_hooks.hook_manager.native_twamm_tick","amount_in" =>
      let (_,r) ← AmountRead.select b
      match r.operation with
      | .slice .. => some .slice
      | _ => none
    | "dlmm.dlmm_pool.swap_direction","amount_used" => some .fund
    | "dlmm.dlmm_pool.swap_direction","amount_out" => some .collect
    | "dlmm.dlmm_router.route_swap_impl","amount_out" => some .pay
    | _,_ => none

def labels (fs : List AssetBinding.Function) (ss : List Site) :=
  ss.map fun s => (AssetBinding.bind fs s).bind leg

variable {n : Nat} {ops : List (Op n)} {legs : List (Option Leg)}

def group (w x y z : Op n) :=
  match w.action,x.action,y.action,z.action with
  | .transfer h r q,.transfer r' v q',.transfer v' r'' p,.transfer r''' h' p' =>
    decide (w.asset = x.asset ∧ y.asset = z.asset ∧ w.asset ≠ y.asset ∧
      r ≠ h ∧ r ≠ v ∧ h = h' ∧ r = r' ∧ r = r'' ∧ r = r''' ∧ v = v' ∧
      0 < q ∧ 0 < p ∧ q = q' ∧ p = p')
  | _,_,_,_ => false

def check : List (Option Leg) → List (Op n) → Bool
  | [],[] => true
  | some .slice :: some .fund :: some .collect :: some .pay :: rest, w :: x :: y :: z :: more =>
    group w x y z && check rest more
  | _,_ => false

def accepts (fs : List AssetBinding.Function) (name : String) (ss : List Site) (ops : List (Op n)) :=
  if name = root then check (labels fs ss) ops else true

theorem path {w x y z : Op n} (pass : group w x y z = true) :
    ∃ a b h r v q p, a ≠ b ∧ r ≠ h ∧ r ≠ v ∧ 0 < q ∧ 0 < p ∧
      [w,x,y,z] = Flows.route a b h r v q p := by
  obtain ⟨a,u⟩ := w
  obtain ⟨b,i⟩ := x
  obtain ⟨c,j⟩ := y
  obtain ⟨d,k⟩ := z
  simp only [group] at pass
  split at pass
  · obtain ⟨rfl,rfl,ab,rh,rv,rfl,rfl,rfl,rfl,rfl,hq,hp,rfl,rfl⟩ := of_decide_eq_true pass
    exact ⟨_,_,_,_,_,_,_,ab,rh,rv,hq,hp,rfl⟩
  · contradiction

inductive Cycles : List (Option Leg) → List (Op n) → Prop where
  | nil : Cycles [] []
  | step {ls : List (Option Leg)} {xs : List (Op n)} {a b h r v q p} :
    a ≠ b → r ≠ h → r ≠ v → 0 < q → 0 < p → Cycles ls xs →
    Cycles (some .slice :: some .fund :: some .collect :: some .pay :: ls)
      (Flows.route a b h r v q p ++ xs)

theorem cycles (pass : check legs ops = true) : Cycles legs ops := by
  induction legs,ops using check.induct with
  | case1 => exact .nil
  | case2 rest w x y z more ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨a,b,h,r,v,q,p,ab,rh,rv,hq,hp,seq⟩ := path first
    change Cycles _ ([w,x,y,z] ++ more)
    rw [seq]
    exact .step ab rh rv hq hp (ih last)
  | case3 => rw [check] at pass <;> first | contradiction | assumption

theorem balanced {a b : Ledger.Asset} {h r v : Fin n} {q p : Nat}
    {auth : Ledger.Admit n} {s t : Ledger.State n}
    (diff : a ≠ b) (rh : r ≠ h) (rv : r ≠ v)
    (ran : Ledger.run auth s (Flows.route a b h r v q p) = some t) :
    ∀ coin, t.balance coin r = s.balance coin r :=
  Flows.router_flat diff rh rv ran

end SoraSwap.AmountRoute

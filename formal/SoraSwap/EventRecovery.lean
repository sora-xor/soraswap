/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventJournal

/-! Recover ordered gross movements from accepted events, independently of
the journal's labels, ledger and final balances. Paired balance deltas and
the explicit transfer record describe one movement. -/
namespace SoraSwap.EventRecovery
open StateRoot (Bytes)
open EventProjection (Effect Item Indexed)
open AssetEmission (Rules Presence eligible group core fresh prefixEvents)
open EventJournal (Realized atPositions)
open AssetHistory (Journal)
open Ledger (Asset State Op)
open KeyedAssets (Registry)

inductive Move where
  | register (key : Bytes)
  | transfer (source destination : Bytes) (q : Nat)
  | mint (key wallet : Bytes) (q : Nat)
  | burn (key wallet : Bytes) (q : Nat)
  deriving DecidableEq

variable {n : Nat}

def move (r : Registry n) (o : Op n) :=
  let key := r.definition o.asset
  let wallet := r.wallet o.asset
  match o.action with
  | .registerOnce => Move.register key
  | .transfer i j q => .transfer (wallet i) (wallet j) q
  | .mint j q => .mint key (wallet j) q
  | .burn i q => .burn key (wallet i) q

def relevant : Effect Nat → Bool
  | .created .. | .closed .. => false
  | _ => true

def atoms (rows : List Indexed) :=
  ((rows.map Indexed.item).map Item.effect).filter relevant

def parse (resolve : Bytes → Option Bytes) : List (Effect Nat) → Option (List Move)
  | [] => some []
  | .registered k _ :: tail => (parse resolve tail).map (.register k :: ·)
  | .total k _ :: .added dst q :: tail => do
    let w ← resolve dst
    return .mint k w q :: (← parse resolve tail)
  | .total k _ :: .removed src q :: tail => do
    let w ← resolve src
    return .burn k w q :: (← parse resolve tail)
  | .removed src q :: .added dst a :: .transferred x y z :: tail => do
    guard (src = x ∧ dst = y ∧ q = a ∧ q = z)
    return .transfer x y q :: (← parse resolve tail)
  | _ => none

def recover (resolve : Bytes → Option Bytes) (rows : List Indexed) := parse resolve (atoms rows)

variable {r : Rules n} {b : KeyedAssets.Checkpoint} {s t : State n} {p last : Presence}
  {o : Op n} {rows : List Indexed} {js : Journal n}

theorem strip (r : Rules n) (p : Presence) (o : Op n) :
    (prefixEvents r p o).filter relevant = [] := by
  cases h : o.action <;> simp [prefixEvents,h,fresh,relevant]

theorem head (ok : eligible r b o = true) (i : Nat) :
    recover r.resolve (atPositions i (group r p s t o) ++ rows) =
      (recover r.resolve rows).map (move r.keys o :: ·) := by
  have parts : atoms (atPositions i (group r p s t o) ++ rows) =
      (core r s t o).filter relevant ++ atoms rows := by
    simp only [atoms,List.map_append,EventJournal.items,group,List.map_map,
      show Item.effect ∘ Item.mk (r.domain o.asset) = (id : Effect Nat → Effect Nat) from rfl,
      List.map_id,List.filter_append,strip,List.nil_append]
  unfold recover
  rw [parts]
  cases h : o.action with
  | mint j q =>
    simp only [eligible,h,decide_eq_true_eq] at ok
    by_cases once : s.policy o.asset = .once <;>
      simp [core,h,move,once,List.filter_cons,relevant,parse,ok] <;>
      cases parse r.resolve (atoms rows) <;> rfl
  | burn j q =>
    simp only [eligible,h,decide_eq_true_eq] at ok
    simp [core,h,move,List.filter_cons,relevant,parse,ok]
    cases parse r.resolve (atoms rows) <;> rfl
  | transfer i j q =>
    simp [core,h,move,List.filter_cons,relevant,parse]
    cases parse r.resolve (atoms rows) <;> rfl
  | registerOnce => simp [core,h,move,List.filter_cons,relevant,parse]

theorem gross (pass : Realized r b s p js rows t last) :
    recover r.resolve rows = some (js.map fun e => move r.keys e.2) := by
  induction pass with
  | nil => rfl
  | cons i ok _ _ ih =>
    rw [head ok,ih]
    rfl

/-- Identical accepted emissions force identical ordered movements.
There is no netting, even on self transfers or offsetting changes. -/
theorem unique {s' t' : State n} {p' last' : Presence}
    {b' : KeyedAssets.Checkpoint} {ys : Journal n} {rs : List Indexed}
    (a : Realized r b s p js rows t last)
    (b2 : Realized r b' s' p' ys rs t' last')
    (same : atoms rows = atoms rs) :
    js.map (fun e => move r.keys e.2) = ys.map (fun e => move r.keys e.2) := by
  have eq : recover r.resolve rows = recover r.resolve rs := congrArg (parse r.resolve) same
  rw [gross a,gross b2] at eq
  exact Option.some.inj eq

end SoraSwap.EventRecovery

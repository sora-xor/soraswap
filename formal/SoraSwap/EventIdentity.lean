/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventRecovery

/-! Decode a journal independently using the caller's reverse directory.
The check only needs inverses for selected wallets and definitions. -/
namespace SoraSwap.EventIdentity
open StateRoot (Bytes)
open EventProjection (Indexed)
open EventRecovery (Move recover move)
open AssetEmission (Rules Presence)
open AssetHistory (Journal)
open KeyedAssets (Registry Checkpoint)
open EventJournal (Realized)
open Ledger (State Asset Op)

variable {n : Nat}

structure Index (n : Nat) where
  definition : Bytes → Option Asset
  wallet : Bytes → Option (Asset × Fin n)

def aligns (r : Registry n) (d : Index n) (a : Asset) :=
  decide (d.definition (r.definition a) = some a) &&
    (List.finRange n).all fun i => decide (d.wallet (r.wallet a i) = some (a,i))

def check (r : Registry n) (d : Index n) (js : Journal n) :=
  (KeyedAssets.selected js).all (aligns r d)

def invert (d : Index n) : Move → Option (Op n)
  | .register k => do return ⟨← d.definition k,.registerOnce⟩
  | .transfer x y q => do
    let (a,i) ← d.wallet x
    let (b,j) ← d.wallet y
    guard (a = b)
    return ⟨a,.transfer i j q⟩
  | .mint k y q => do
    let (a,j) ← d.wallet y
    guard (d.definition k = some a)
    return ⟨a,.mint j q⟩
  | .burn k x q => do
    let (a,i) ← d.wallet x
    guard (d.definition k = some a)
    return ⟨a,.burn i q⟩

def decode (d : Index n) (resolve : Bytes → Option Bytes) (rows : List Indexed) :=
  (recover resolve rows).bind (List.mapM (invert d))

variable {r : Rules n} {d : Index n} {js : Journal n} {b : Checkpoint}
  {s t : State n} {p last : Presence} {rows : List Indexed}

theorem inverse {keys : Registry n} {o : Op n} (ok : aligns keys d o.asset = true) :
    invert d (move keys o) = some o := by
  obtain ⟨a,act⟩ := o
  simp only [aligns,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have wallets (i : Fin n) := ok.2 i (by simp)
  cases act <;> simp [move,invert,ok.1,wallets,guard]

theorem sequence {keys : Registry n} (ok : ∀ e ∈ js, aligns keys d e.2.asset = true) :
    (js.map fun e => move keys e.2).mapM (invert d) = some (js.map Prod.snd) := by
  induction js with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons,List.mapM_cons,inverse (ok head List.mem_cons_self),
      ih (fun e h => ok e (List.mem_cons_of_mem _ h))]
    rfl

theorem amounts (ok : check r.keys d js = true) (pass : Realized r b s p js rows t last) :
    decode d r.resolve rows = some (js.map Prod.snd) := by
  rw [decode,EventRecovery.gross pass,Option.bind_some]
  apply sequence
  intro e seen
  exact List.all_eq_true.mp ok _ (by
    simp only [KeyedAssets.selected,List.mem_eraseDups]
    exact List.mem_map.mpr ⟨e,seen,rfl⟩)

/-- Fixing the reverse directory and resolution, the events determine
the entire operation list. No common entry labels, account balances,
authorization functions or state roots are needed for this conclusion. -/
theorem unique {r' : Rules n} {s' t' : State n} {p' last' : Presence}
    {b' : Checkpoint} {ys : Journal n} {rs : List Indexed}
    (a : Realized r b s p js rows t last) (ka : check r.keys d js = true)
    (other : Realized r' b' s' p' ys rs t' last') (kb : check r'.keys d ys = true)
    (same : EventRecovery.atoms rows = EventRecovery.atoms rs)
    (resolution : r.resolve = r'.resolve) :
    js.map Prod.snd = ys.map Prod.snd := by
  have eq : decode d r.resolve rows = decode d r'.resolve rs := by
    rw [decode,decode,recover,recover,same,resolution]
  rw [amounts ka a,amounts kb other] at eq
  exact Option.some.inj eq

end SoraSwap.EventIdentity

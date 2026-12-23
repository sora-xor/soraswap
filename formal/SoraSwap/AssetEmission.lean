/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventWire
import SoraSwap.KeyedCoverage

/-! Expected external events of transparent quantity operations. Apply the
wallet lifecycle to physical keys, including a stored zero, separately from
arithmetic. A supply change may refer to an unqualified original asset ID.
Resolve it independently before accepting the emission. -/
namespace SoraSwap.AssetEmission
open StateRoot (Bytes)
open EventProjection (Effect Item)
open Ledger (State Asset Op)
open KeyedAssets (Registry Checkpoint)
open KeyedDefinition (View read current)

variable {n : Nat}

structure Rules (n : Nat) where
  keys : Registry n
  domain : Asset → Option Bytes
  registration : Asset → Bytes
  issuer : Asset → Bytes
  declared : Asset → Fin n → Bytes
  resolve : Bytes → Option Bytes

abbrev Presence := Bytes → Bool

def presence (c : KeyedAssets.Tables) : Presence := fun k => (c.cash.image k).isSome

def assign (p : Presence) (k : Bytes) (value : Bool) : Presence :=
  fun x => if x = k then value else p x

def next (r : Rules n) (p : Presence) (t : State n) (o : Op n) : Presence :=
  let wallet := r.keys.wallet o.asset
  let debit := fun i => assign p (wallet i) (decide (0 < t.balance o.asset i))
  match o.action with
  | .registerOnce => p
  | .transfer i j _ => assign (debit i) (wallet j) true
  | .mint j _ => assign p (wallet j) true
  | .burn i _ => debit i

/-- Registration emits the original alias, while World stores it in a
separate index. The fourth stable field is the optional alias. -/
def persisted (x : View) := x.stable.set 3 [0]

def creation (k initial : Bytes) (closing : Option Bytes) :=
  match read k initial, closing.bind (read k) with
  | some first,some last =>
    decide (first.policy = Ledger.Policy.once ∧ first.quantity = 0 ∧ last.stable = persisted first)
  | _,_ => false

def eligible (r : Rules n) (b : Checkpoint) (o : Op n) :=
  let a := o.asset
  let key := r.keys.definition a
  match o.action with
  | .registerOnce => (b.initial.assets.image key).isNone &&
    creation key (r.registration a) (b.final.assets.image key)
  | .transfer .. => true
  | .mint i _ | .burn i _ => decide (r.resolve (r.declared a i) = some (r.keys.wallet a i))

def fresh (p : Presence) (k : Bytes) : List (Effect Nat) :=
  if p k then [] else [.created k 0]

def core (r : Rules n) (s t : State n) (o : Op n) : List (Effect Nat) :=
  let a := o.asset
  let wallet := r.keys.wallet a
  let k := r.keys.definition a
  let total := Effect.total k (t.supply a)
  match o.action with
  | .registerOnce => [.registered k (r.registration a)]
  | .transfer i j q => [.removed (wallet i) q,.added (wallet j) q,
      .transferred (wallet i) (wallet j) q]
  | .mint j q => [total,.added (r.declared a j) q] ++
      if s.policy a = .once then [.closed k q (r.issuer a)] else []
  | .burn i q => [total,.removed (r.declared a i) q]

def prefixEvents (r : Rules n) (p : Presence) (o : Op n) : List (Effect Nat) :=
  match o.action with
  | .transfer _ j _ | .mint j _ => fresh p (r.keys.wallet o.asset j)
  | _ => []

def group (r : Rules n) (p : Presence) (s t : State n) (o : Op n) : List (Item Nat) :=
  (prefixEvents r p o ++ core r s t o).map (Item.mk (r.domain o.asset))

variable {r : Rules n} {p : Presence} {s t : State n} {o : Op n} {a : Asset}
  {i : Fin n} {q : Nat} {b : Checkpoint} {k : Bytes}

theorem registered (ok : eligible r b ⟨a,.registerOnce⟩ = true) :
    let id := r.keys.definition a
    b.initial.assets.image id = none ∧
    ∃ first last raw, read id (r.registration a) = some first ∧
      b.final.assets.image id = some raw ∧ read id raw = some last ∧
      first.policy = Ledger.Policy.once ∧ first.quantity = 0 ∧ last.stable = persisted first := by
  simp only [eligible,Bool.and_eq_true,Option.isNone_iff_eq_none,creation] at ok
  obtain ⟨absent,matchDef⟩ := ok
  split at matchDef <;> try contradiction
  rename_i first last original stored
  obtain ⟨raw,seen,parsed⟩ := Option.bind_eq_some_iff.mp stored
  exact ⟨absent,first,last,raw,original,seen,parsed,of_decide_eq_true matchDef⟩

theorem resolved (ok : eligible r b ⟨a,.mint i q⟩ = true ∨
    eligible r b ⟨a,.burn i q⟩ = true) :
    r.resolve (r.declared a i) = some (r.keys.wallet a i) := by
  simpa [eligible] using ok

theorem unaffected {e : AssetAccess.Entry} (outside : k ∉ KeyedAssets.balanceKeys r.keys [(e,o)]) :
    next r p t o k = p k := by
  cases h : o.action <;> simp [KeyedAssets.balanceKeys,h] at outside <;>
    simp_all [next,assign]

theorem nonempty (r : Rules n) (p : Presence) (s t : State n) (o : Op n) :
    group r p s t o ≠ [] := by
  cases h : o.action <;> simp [group,core,h]

end SoraSwap.AssetEmission

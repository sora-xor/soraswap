/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageReads
import SoraSwap.BridgeRetirementBatch

/-! Link the typed records at the invocation's opening root to the
particular route and message. Only a proved absence enables a default.
Use the selected iteration's opening lock, including earlier retirements. -/
namespace SoraSwap.BridgeStorageTerms
open BridgeStorageWire (Scope)
open BridgeStorageReads (Values data)
open BridgeRetirement (Permit Item Book Trace Retired total)
open BridgePosted (Manager)
open AssetInstruction (Resolution)
open StateCell (Codec)
open AssetValues (Value)

variable {n : Nat}

def scope (c : Codec) (m : Manager n) (p : Permit n) (coin : String) : Scope :=
  ⟨c,m.address,m.name p.route,m.name p.message,m.name p.key,coin⟩

def resolve (r : Resolution n) (v : Option (Option Value)) :=
  match v with
  | some (some (.account name)) => r.account name
  | _ => none

def useDefault (v other : Option (Option Value)) :=
  match v with
  | some none => other
  | _ => v

def zero (v : Option (Option Value)) :=
  v = some none ∨ v = some (some (.integer 0))

instance (v) : Decidable (zero v) := by unfold zero; infer_instance

def required (m : Manager n) (r : Resolution n) (p : Permit n)
    (coin : String) (locked : Nat) (vs : Values) :=
  r.asset coin = some (m.registry.asset p.key) ∧
  resolve r (vs 652) = some p.authority ∧
  vs 741 = some (some (.name (m.name p.key))) ∧ vs 3756 = vs 741 ∧
  (resolve r (vs 759)).isSome = true ∧ vs 1654 = some (some (.integer 1)) ∧
  (vs 3920).join.isSome = true ∧
  useDefault (vs 3902) (vs 3920) = some (some (.asset coin)) ∧
  zero (vs 1098) ∧ zero (vs 1710) ∧
  resolve r (vs 4115) = some m.treasury ∧
  resolve r (useDefault (vs 4097) (vs 4115)) = some p.vault ∧
  vs 407 = some (some (.asset coin)) ∧ (resolve r (vs 425)).isSome = true ∧
  zero (vs 1160) ∧ vs 1216 = some (some (.quantity locked))

instance (m : Manager n) (r p coin locked vs) :
    Decidable (required m r p coin locked vs) := by
  unfold required
  infer_instance

variable {m : Manager n} {r : Resolution n} {p : Permit n} {x : Item n}
  {s t u : Book n} {ps : List (Permit n)} {xs : List (Item n)}
  {xor : Ledger.Asset} {coin : String} {locked i : Nat} {vs : Values}

theorem localRoute (ok : required m r p coin locked vs) :
    vs 3756 = some (some (.name (m.name p.key))) ∧
    (resolve r (vs 4097) = some p.vault ∨ vs 4097 = some none ∧ m.treasury = p.vault) ∧
    zero (vs 1160) ∧ zero (vs 1710) ∧ vs 1216 = some (some (.quantity locked)) := by
  obtain ⟨_,_,key,same,_,_,_,_,_,fresh,treasury,vault,_,_,home,balance⟩ := ok
  refine ⟨same.trans key,?_,home,fresh,balance⟩
  unfold useDefault at vault
  split at vault
  · exact .inr ⟨by assumption,Option.some.inj (treasury.symm.trans vault)⟩
  · exact .inl vault

/-- A position in the approved schedule determines the opening quantity.
The settlement step supplies the matching closing book. -/
theorem position (h : Trace m.registry xor s ps xs u)
    (atPair : (ps.zip xs)[i]? = some (p,x)) :
    ∃ before after, Retired m.registry xor before after p x ∧
      before.cash.locked p.key + total (ps.take i) p.key = s.cash.locked p.key := by
  induction h generalizing i with
  | nil => simp at atPair
  | @more first mid last q y qs ys one tail ih =>
    cases i with
    | zero =>
      cases Option.some.inj atPair
      exact ⟨first,mid,one,by simp [total]⟩
    | succ i =>
      obtain ⟨a,b,step,previous⟩ := ih (i := i) atPair
      refine ⟨a,b,step,?_⟩
      have change := one.debit p.key
      change a.cash.locked p.key + ((if p.key = q.key then BridgeClaims.units q.payout else 0) +
        total (qs.take i) p.key) = _
      omega

theorem available (h : Trace m.registry xor s ps xs u)
    (atPair : (ps.zip xs)[i]? = some (p,x)) :
    ∃ before after, Retired m.registry xor before after p x ∧
      before.cash.locked p.key = s.cash.locked p.key - total (ps.take i) p.key ∧
      after.cash.locked p.key + BridgeClaims.units p.payout = before.cash.locked p.key := by
  obtain ⟨a,b,step,quantity⟩ := position h atPair
  exact ⟨a,b,step,by omega,by simpa using step.debit p.key⟩

end SoraSwap.BridgeStorageTerms

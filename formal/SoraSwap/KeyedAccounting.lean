/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedAssets

/-! Account directly in decoded keyed-State amounts. The projections
below are total for arithmetic. The proof also requires a successful
parse at every selected key, so a parse error cannot supply a zero. -/
namespace SoraSwap.KeyedAccounting
open KeyedAssets (Registry Tables Checkpoint Covered supply Verified Safe)
open KeyedReceipt (Cut)
open KeyedWorld (World)
open Ledger (State Asset Backed)
open AssetHistory (Journal Reconciled)
open MultiSigner (Step ledger Directory)
open EffectAudit (Permits batches expected)
open SignerTimeline (Population)

variable {n : Nat}

def measured (r : Registry n) (t : Tables) : State n where
  policy a := ((supply (r.definition a) (t.assets.image (r.definition a))).getD (.absent,0)).1
  supply a := ((supply (r.definition a) (t.assets.image (r.definition a))).getD (.absent,0)).2
  balance a i := (KeyedQuantity.balance (t.cash.image (r.wallet a i))).getD 0

def Conserved (r : Registry n) (b : Checkpoint) (a : Asset) (js : Journal n) :=
  let old := measured r b.initial
  let new := measured r b.final
  Reconciled a old new js ∧
  ((List.finRange n).map (old.balance a)).sum = old.supply a ∧
  ((List.finRange n).map (new.balance a)).sum = new.supply a

variable {r : Registry n} {s t : State n} {a : Asset} {b : Checkpoint} {x : Tables}
  {js : Journal n} {u v : World} {cut : Cut}

theorem agrees (ok : Covered r x s a) :
    (measured r x).balance a = s.balance a ∧ (measured r x).supply a = s.supply a ∧
      (measured r x).policy a = s.policy a := by
  constructor
  · funext i
    simp only [measured,ok.2 i,Option.getD_some]
  · simp [measured,ok.1]

theorem accounts (before : Backed s) (after : Backed t)
    (record : Reconciled a s t js) (first : Covered r b.initial s a)
    (last : Covered r b.final t a) : Conserved r b a js := by
  obtain ⟨left,old,prior⟩ := agrees first
  obtain ⟨right,new,final⟩ := agrees last
  obtain ⟨wallets,quantity,create,unlimited,issuance⟩ := record
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [left,right,prior,final,new,old] <;>
    first | exact wallets | exact quantity | exact create | exact unlimited |
      exact issuance | exact before a | exact after a

variable {pop : Population} {xs : List (Step pop n)} {users : Directory} {allow : Permits n}
  {entries : List AssetAccess.Entry}

/-- The effect verifier supplies signed permits, the exact committed
order, failed-batch omission, and debit/credit and supply equations.
The certified table verifier supplies the raw opening and closing rows. -/
theorem signed (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (ok : EffectAudit.accept users s xs allow = true) (backed : Backed s)
    (safe : Safe cut u v b)
    (checked : KeyedAssets.check cut r b s (ledger s xs)
      (expected allow (batches s (SignerAudit.inputs xs))) = true) :
    let js := expected allow (batches s (SignerAudit.inputs xs))
    EffectAudit.Verified entries users s xs allow ∧
    Verified r b s (ledger s xs) js u v ∧
    ∀ e ∈ js, Conserved r b e.2.asset js := by
  have paid := EffectAudit.sound approved mapped ok
  have state := KeyedAssets.checked safe checked
  refine ⟨paid,state,?_⟩
  intro e member
  obtain ⟨_,start,finish⟩ := state.quantities e member
  exact accounts backed (paid.backing backed) (paid.accounts _) start finish

theorem quiet (verified : Verified r b s t [] u v) :
    b.initial.cash.image = b.final.cash.image ∧ b.initial.assets.image = b.final.assets.image := by
  exact ⟨funext fun k => verified.otherBalances k (by simp [KeyedAssets.balanceKeys]),
    funext fun k => verified.otherDefinitions k (by simp [KeyedAssets.supplyKeys])⟩

end SoraSwap.KeyedAccounting

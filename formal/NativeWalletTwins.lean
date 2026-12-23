/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletMovements
import NativePathExample

/-!
Distinct one-transfer records pass the local compact verifier and give
the same payer statement. These synthetic records make no claim about
authorization, signed admission or publication by a running host.
-/
namespace SoraSwap.NativeWalletTwins
open AssetAccess (Entry)
open AssetPath (Rule matchesRule)
open SignedFunding (root unit)
open NativeFunding (payer vault)
open NativeCompact (Record inspect)
open NativePortfolioProof (events)
open NativeWalletMovements (project)
open NativeOperationReadings (balance)
open Iroha (AssetKey)

def other : AssetKey := ⟨⟨2⟩,payer.definition,.global⟩

def segment (k : AssetKey) : NativeEffects.Segment :=
  ⟨[],.move payer k unit,[]⟩

def opening (k : AssetKey) (a b : Nat) : NativeReadSet.Snapshot :=
  ⟨[(payer,some (a * unit)),(k,some (b * unit))],[(payer.definition,some ⟨some 0⟩)],
    [],[(k.account,true)]⟩

def transfer (e : Entry) (k : AssetKey) (a b : Nat) : Record :=
  ⟨[(e,[segment k])],opening k a b⟩

def first (e : Entry) := transfer e vault 3 2
def second (e : Entry) := transfer e other 8 5
def control (e : Entry) := transfer e vault 3 5

def statement (r : Record) := project payer (events [r])
def destination (r : Record) : Option AssetKey :=
  match events [r] with
  | [.move _ k _] => some k
  | _ => none

def peerOpening (r : Record) := (destination r).bind (balance r 0)
def payerOpening (r : Record) := balance r 0 payer

variable {table : List Rule} {e : Entry}

private def replayOK (k : AssetKey) (a b : Nat) :=
  NativeCompact.canonical [segment k] (opening k a b) &&
    NativeEffectCheck.check (NativeReadSet.restore (opening k a b))
      [segment k] [(segment k).operation] (fun _ => 0)

private theorem accepted (path : matchesRule table e [.transfer] = true)
    {k : AssetKey} {a b : Nat} (ok : replayOK k a b = true) :
    inspect table (transfer e k a b) = true := by
  change (NativeCompact.canonical [segment k] (opening k a b) &&
    ((true && matchesRule table e [.transfer]) && true) &&
    NativeEffectCheck.check (NativeReadSet.restore (opening k a b))
      [segment k] [(segment k).operation] (fun _ => 0)) = true
  rw [path]
  simpa only [replayOK,Bool.and_true,Bool.true_and] using ok

structure Twins (table : List Rule) (e : Entry) : Prop where
  one : inspect table (first e) = true
  two : inspect table (second e) = true
  three : inspect table (control e) = true
  rows : statement (first e) = [⟨unit,0⟩]
  same : statement (first e) = statement (second e)
  again : statement (first e) = statement (control e)
  recipients : destination (first e) = some vault ∧ destination (second e) = some other
  payers : payerOpening (first e) = some (some (3 * unit)) ∧
    payerOpening (second e) = some (some (8 * unit))
  peers : peerOpening (first e) = some (some (2 * unit)) ∧
    peerOpening (second e) = some (some (5 * unit))
  closing : balance (first e) 1 vault = some (some (3 * unit)) ∧
    balance (second e) 1 other = some (some (6 * unit))
  fixed : destination (control e) = destination (first e) ∧
    payerOpening (control e) = payerOpening (first e) ∧
    peerOpening (control e) = some (some (5 * unit))
  distinct : first e ≠ second e

theorem twins (path : matchesRule table e [.transfer] = true) : Twins table e := by
  refine ⟨accepted path (by decide +kernel),accepted path (by decide +kernel),
    accepted path (by decide +kernel),rfl,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ?_,⟨rfl,rfl,rfl⟩,?_⟩
  · constructor <;>
      simp only [balance,NativeOperationReadings.read,NativeOperationReadings.stream,first,second,
        transfer,NativeSlice.rows,List.flatMap_cons,List.flatMap_nil] <;>
      decide +kernel
  · intro same
    have bad : some vault = some other := congrArg destination same
    exact (by decide : some vault ≠ some other) bad

/-- One fixed decoder must work for every locally accepted record. -/
def Determines {α : Type} (table : List Rule) (field : Record → α) : Prop :=
  ∃ f : List FundingPlan.Flow → α, ∀ r, inspect table r = true → f (statement r) = field r

theorem incompatible {α : Type} {field : Record → α} {r s : Record}
    (left : inspect table r = true) (right : inspect table s = true)
    (same : statement r = statement s) (diff : field r ≠ field s) :
    ¬ Determines table field := by
  rintro ⟨f,correct⟩
  apply diff
  rw [← correct r left,← correct s right,same]

structure Limits (table : List Rule) : Prop where
  record : ¬ Determines table id
  recipient : ¬ Determines table destination
  openingPayer : ¬ Determines table payerOpening
  openingPeer : ¬ Determines table peerOpening

theorem limits (pair : Twins table e) : Limits table := by
  refine ⟨incompatible pair.one pair.two pair.same pair.distinct,
    incompatible pair.one pair.two pair.same ?_,
    incompatible pair.one pair.two pair.same ?_,
    incompatible pair.one pair.three pair.again ?_⟩
  · rw [pair.recipients.1,pair.recipients.2]
    decide
  · rw [pair.payers.1,pair.payers.2]
    decide
  · rw [pair.peers.1,pair.fixed.2.2]
    decide

def Example (table : List Rule) : Prop :=
  (∃ e, e.name = root ∧ Twins table e) ∧ Limits table

theorem verified (found : NativePath.Reserve.present table = true) : Example table := by
  simp only [NativePath.Reserve.present,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at found
  obtain ⟨r,mem,name,pass⟩ := found
  have path : matchesRule table r.entry [.transfer] = true :=
    List.any_eq_true.mpr ⟨r,mem,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,pass⟩⟩
  exact ⟨⟨r.entry,name,twins path⟩,limits (twins path)⟩

end SoraSwap.NativeWalletTwins

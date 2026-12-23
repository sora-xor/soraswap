/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOwnerRules
import SoraSwap.BodyCodec

/-!
Synthetic owner-policy examples. Index 0 is the signer's account, 1 is a
delegated vault and 2 is another protected account. The base permit grants
the entire proposed list so that each refusal comes from the owner policy.
These examples check the filter only, before ledger admission or execution.
-/
namespace SoraSwap.NativeOwnerExamples

open SigningFiles (Bytes)
open SigningBoundary (Seed)
open SignerTimeline (Population)
open NativeOwnerRules
open Authority.Projection (authority)
open Ledger (Op)

private theorem indices (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- Synthetic account commitments have different class or curve headers,
    independently of the signer's digest. -/
def identifier (pk : Seed) (i : Fin 3) : Bytes :=
  if i = 0 then AccountHeader.identifier pk.val
  else if i = 1 then 12 :: 0 :: List.replicate 48 17
  else 4 :: 2 :: List.replicate 48 34

private theorem valid (pk : Seed) (i : Fin 3) : I105.Projection.valid (identifier pk i) = true := by
  rcases indices i with rfl | rfl | rfl
  · exact I105.ed_valid pk.val
  · rfl
  · rfl

def account (pk : Seed) (i : Fin 3) := bigEndian.name (identifier pk i)

theorem distinct {pk : Seed} {i j : Fin 3} : account pk i = account pk j ↔ i = j := by
  refine ⟨fun eq => ?_, fun same => same ▸ rfl⟩
  let slot : Bytes → Fin 3 := fun bs =>
    if bs.take 2 = [4, 1] then 0 else if bs.take 2 = [12, 0] then 1 else 2
  have back (k : Fin 3) : slot (identifier pk k) = k := by
    rcases indices k with rfl | rfl | rfl <;> rfl
  exact (back i).symm.trans ((congrArg slot
    (bigEndian.injective (valid pk i) (valid pk j) eq)).trans (back j))

def layout (pk : Seed) : NativeScale.Layout 3 where
  id a := ⟨a⟩
  key a i := ⟨account pk i, ⟨a⟩, if a = 7 then .global else .dataspace ⟨a⟩⟩
  spec _ := ⟨some 28⟩
  definition _ _ := rfl
  distinct eq := congrArg Iroha.AssetDefId.id eq
  separated eq := distinct.mp (congrArg Iroha.AssetKey.account eq)

def protect (pk : Seed) (id : Iroha.AccountId) := decide (id ≠ account pk 1)

def fields (d : UInt16) (pk : Seed) : Submission.Fields :=
  fun k => if k = "authority" then some (authority d pk) else none

def request (d : UInt16) (pk : Seed) : CanonicalRequest.Accepted :=
  ⟨⟨List.replicate 32 1, "POST".toUTF8.data.toList, "/v1/contracts/call".toUTF8.data.toList,
    [], BodyCodec.encode (fields d pk), 3, [65, 66, 67]⟩,
    ⟨by simp,
      by change (10 : UInt8) ∉ "/v1/contracts/call".toUTF8.data.toList; decide +kernel,
      by
        intro b h
        change b ∈ [65, 66, 67] at h
        simp at h
        rcases h with rfl | rfl | rfl <;> decide⟩⟩

theorem recovered (d : UInt16) (pk : Seed) :
    BodyCodec.decode (request d pk).val.body "authority" = some (authority d pk) := by
  have ok : BodyCodec.Valid (fields d pk) := by
    intro k s found
    unfold fields at found
    split at found
    · subst k
      exact ⟨by decide, by intro h; contradiction⟩
    · contradiction
  change BodyCodec.decode (BodyCodec.encode (fields d pk)) "authority" = _
  rw [BodyCodec.round_trip ok]
  rfl

def review (p : Population) (chain quoted : UInt16) (ops : List (Op 3)) :=
  let pk := p.verification 0
  restrict {p with fields := fun _ => BodyCodec.decode} chain bigEndian (protect pk)
    (layout pk) (fun _ _ => some ops) 0 (request quoted pk).val

def foreignDebit (o : Op 3) : Bool :=
  match o.action with
  | .transfer i _ q | .burn i q => decide (i = 2 ∧ 0 < q)
  | _ => false

private theorem control (pk : Seed) (o : Op 3) :
    controls (protect pk) (owner bigEndian pk) ((layout pk).event o) = true ↔
      foreignDebit o = false := by
  have own : owner bigEndian pk = account pk 0 := rfl
  rcases o with ⟨a, act⟩
  cases act <;> simp [NativeScale.Layout.event, layout, controls, own, protect, distinct, foreignDebit]
  all_goals omega

variable {p : Population} {d e : UInt16} {ops out : List (Op 3)}

/-- Characterize every successful filtered list in the fixture. -/
theorem review_iff : review p d e ops = some out ↔
    ops = out ∧ e = d ∧ ∀ o ∈ out, foreignDebit o = false := by
  have text : authority e (p.verification 0) = authority d (p.verification 0) ↔ e = d :=
    ⟨fun same => (Authority.agree same).1, fun same => same ▸ rfl⟩
  simp only [review, restrict_iff, Option.some.injEq, recovered, text, ← controls_iff, control]

def settlement : List (Op 3) :=
  [⟨7, .transfer 0 1 5⟩, ⟨7, .transfer 1 2 3⟩, ⟨9, .transfer 0 0 2⟩]

theorem accepted (p : Population) (d : UInt16) :
    review p d d settlement = some settlement :=
  review_iff.mpr ⟨rfl, rfl, by decide +kernel⟩

theorem wrong_chain (p : Population) (different : e ≠ d) (ops : List (Op 3)) :
    review p d e ops = none := by
  cases ok : review p d e ops with
  | none => rfl
  | some out => exact False.elim (different (review_iff.mp ok).2.1)

private theorem reject (p : Population) (d : UInt16) (pre post : List (Op 3))
    (o : Op 3) (bad : foreignDebit o = true) :
    review p d d (pre ++ o :: post) = none := by
  cases ok : review p d d (pre ++ o :: post) with
  | none => rfl
  | some out =>
    obtain ⟨rfl, _, clean⟩ := review_iff.mp ok
    have := clean o (by simp)
    simp [bad] at this

/-- Even a single unit from account 2, at any position and on any asset,
    refuses the entire list. The transfer destination may be account 2. -/
theorem inserted (p : Population) (d : UInt16) (pre post : List (Op 3))
    (a : Ledger.Asset) (dst : Fin 3) {q : Nat} (positive : 0 < q) :
    review p d d (pre ++ ⟨a, .burn 2 q⟩ :: post) = none ∧
    review p d d (pre ++ ⟨a, .transfer 2 dst q⟩ :: post) = none := by
  constructor <;> apply reject <;> simp [foreignDebit, positive]

def refunded : List (Op 3) := [⟨7, .transfer 2 1 3⟩, ⟨7, .transfer 1 2 3⟩]

/-- Both operations use the same asset. Credit exactly restores the
    debit at every index, yet the first operation still fails the filter. -/
theorem refund_refused (p : Population) (d : UInt16) :
    (∀ i, (refunded.map fun o => Ledger.debit i o.action).sum =
      (refunded.map fun o => Ledger.credit i o.action).sum) ∧
    review p d d refunded.tail = some refunded.tail ∧ review p d d refunded = none := by
  exact ⟨by decide +kernel, review_iff.mpr ⟨rfl, rfl, by decide +kernel⟩,
    (inserted p d [] refunded.tail 7 1 (q := 3) (by decide)).2⟩

end SoraSwap.NativeOwnerExamples

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeOwnerExamples.distinct, `SoraSwap.NativeOwnerExamples.recovered,
      `SoraSwap.NativeOwnerExamples.review_iff, `SoraSwap.NativeOwnerExamples.accepted,
      `SoraSwap.NativeOwnerExamples.wrong_chain, `SoraSwap.NativeOwnerExamples.inserted,
      `SoraSwap.NativeOwnerExamples.refund_refused] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked owner, delegated vault, wrong chain and refunded nonowner permit cases"

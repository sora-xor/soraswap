/- SPDX-License-Identifier: Apache-2.0 -/
import NativePermits
import NativeWallet

/-!
An optional restriction of the ordered permit table. Bind the request's
authority to its public verification key and check every positive move or
burn from a protected account against that key's account ID. The caller
supplies the account naming convention, layout and protected account set.
-/
namespace SoraSwap.NativeOwnerRules

open Iroha (AccountId AssetKey LedgerEvent)
open NativeWallet (paid)
open NativeScale (Layout)
open SigningFiles (Bytes)
open SigningBoundary (Seed)
open SignerTimeline (Population)
open SignerCommitment.Projection (ed Key)
open Authority.Projection (authority)
open I105.Projection (valid)
open EffectAudit (Permits)

/-- Account IDs in the Iroha ledger model have natural-number names.
    Only valid 50-byte identifiers need to be distinguished. -/
structure Encoding where
  name : Bytes → AccountId
  injective : ∀ {a b}, valid a = true → valid b = true → name a = name b → a = b

/-- One concrete assignment of names, using the entire identifier. -/
def bigEndian : Encoding where
  name a := ⟨I105Radix.number a⟩
  injective := by
    intro a b left right same
    have eq : I105Radix.number a = I105Radix.number b := congrArg AccountId.id same
    exact (I105Radix.bytes_number a (I105.bounds left).1).symm.trans
      ((congrArg I105Radix.bytes eq).trans (I105Radix.bytes_number b (I105.bounds right).1))

def owner (enc : Encoding) (pk : Seed) := enc.name (AccountHeader.identifier pk.val)

theorem owner_agree {enc : Encoding} {pk q : Seed} (h : owner enc pk = owner enc q) :
    pk = q ∨ SignerCommitment.Collision AccountHeader.blake (ed pk) (ed q) := by
  have identifier := enc.injective (I105.ed_valid pk.val) (I105.ed_valid q.val) h
  have first := SignerCommitment.header_derivation pk
  rw [identifier] at first
  refine (SignerCommitment.agreement first (SignerCommitment.header_derivation q)).2.imp_left ?_
  intro keys
  exact Subtype.ext (congrArg Key.payload keys)

/-- Check the gross debit. In particular a self-transfer pays its full
    amount before being credited, and the scope never exempts a source. -/
def controls (protect : AccountId → Bool) (payer : AccountId) : LedgerEvent → Bool
  | .move src _ q | .burn src q =>
    decide (0 < q → protect src.account = true → src.account = payer)
  | _ => true

variable {n : Nat} {p : Population} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {allow : Permits n}

private theorem source (src : AssetKey) (payer : AccountId) (q : Nat) :
    (0 < q → protect src.account = true → src.account = payer) ↔
      ∀ key : AssetKey, 0 < (if key = src then q else 0) →
        protect key.account = true → key.account = payer := by
  constructor
  · intro check key pos
    split at pos
    · subst key
      exact check pos
    · contradiction
  · intro all pos
    exact all src (by simpa using pos)

theorem controls_iff (payer : AccountId) (e : LedgerEvent) :
    controls protect payer e = true ↔
      ∀ key, 0 < paid key e → protect key.account = true → key.account = payer := by
  cases e <;> simp only [controls, paid, decide_eq_true_eq]
  all_goals first | exact source _ _ _ | simp

def restrict (p : Population) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (allow : Permits n) : Permits n := fun k req => do
  let ops ← allow k req
  let pk := p.verification k
  if p.fields k req.body "authority" = some (authority chain pk) ∧
      ops.all (fun o => controls protect (owner enc pk) (m.event o)) then
    some ops
  else none

theorem restrict_iff {k : Nat} {req : CanonicalRequest.Request} {ops : List (Ledger.Op n)} :
    restrict p chain enc protect m allow k req = some ops ↔
    allow k req = some ops ∧
    p.fields k req.body "authority" = some (authority chain (p.verification k)) ∧
    ∀ o ∈ ops, ∀ key, 0 < paid key (m.event o) → protect key.account = true →
      key.account = owner enc (p.verification k) := by
  simp only [restrict, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨xs, permitted, result⟩
    split at result
    · rename_i checks
      cases result
      exact ⟨permitted, checks.1, fun o mem =>
        (controls_iff _ _).mp (List.all_eq_true.mp checks.2 o mem)⟩
    · contradiction
  · rintro ⟨permitted, checks⟩
    exact ⟨ops, permitted, ite_eq_left ⟨checks.1, List.all_eq_true.mpr fun o mem =>
      (controls_iff _ _).mpr (checks.2 o mem)⟩⟩

/-- With a fixed permit table the decisions depend only on the public
    verification keys and request decoders supplied by the population. -/
theorem independent {q : Population} (verification : p.verification = q.verification)
    (fields : p.fields = q.fields) :
    restrict p chain enc protect m allow = restrict q chain enc protect m allow := by
  unfold restrict
  rw [verification, fields]

theorem audit_independent {q : Population} {users : MultiSigner.Directory} {s : Ledger.State n}
    {xs : List (MultiSigner.Step p n)} {ys : List (MultiSigner.Step q n)}
    (verification : p.verification = q.verification) (fields : p.fields = q.fields)
    (hashes : p.sha = q.sha) (observed : SignerAudit.inputs xs = SignerAudit.inputs ys) :
    EffectAudit.accept users s xs (restrict p chain enc protect m allow) =
    EffectAudit.accept users s ys (restrict q chain enc protect m allow) := by
  rw [independent verification fields]
  exact EffectAudit.independent hashes fields observed

end SoraSwap.NativeOwnerRules

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeOwnerRules.bigEndian, `SoraSwap.NativeOwnerRules.owner_agree,
      `SoraSwap.NativeOwnerRules.controls_iff, `SoraSwap.NativeOwnerRules.restrict_iff,
      `SoraSwap.NativeOwnerRules.independent, `SoraSwap.NativeOwnerRules.audit_independent] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked protected native account debits against public key-derived authorities"

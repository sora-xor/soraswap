/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletScreen

namespace WalletHistory
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged Reconciled full selected extras auxiliary)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey burnedBy)
open NativeWallet (paid received volume)
open Native (debit credit)
open NativeC10Conservation (Closing)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}

variable {s : Ledger.State n} {id : Nat}
  {u : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged}
open NativeLegs (Cut localState incoming outgoing)
open NativeC10HistoryApproval (Authorized Signer)
open WriterCredentials (Confidential outputs Protected)
open NativeOwnerRules (owner)

open WalletRegistry (ids InScope)
open WalletScreen (release)


/-- Include the key on any tagged batch, even if another profile submitted it. -/
def posted (p : Population) (bs : List (Batch n)) (id : Nat) :=
  bs.any fun b => b.tag.any fun t => decide (p.verification t.1 = p.verification id)

theorem posted_iff : posted p bs id = true ↔
    ∃ b ∈ bs, ∃ j req, b.tag = some (j,req) ∧ p.verification j = p.verification id := by
  simp only [posted,List.any_eq_true,Option.any_eq_true,decide_eq_true_eq,Prod.exists]

theorem guard (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id)) : protect key.account = true := by
  rw [account]
  exact (WalletRegistry.valid_iff.mp (WalletScreen.accepted.mp ok).2.1).2.1 id
    (WalletRegistry.member.mpr hit)

theorem matching (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id) {j : Nat} {b : Batch n}
    {req : CanonicalRequest.Accepted}
    (signer : Signer chain p s steps ps forms secrets b j req)
    (same : owner enc (p.verification j) = owner enc (p.verification id)) :
    p.verification j = p.verification id := by
  have agree := (WalletRegistry.valid_iff.mp (WalletScreen.accepted.mp ok).2.1).2.2
  exact agree j (WalletRegistry.member.mpr (.inl signer.used)) id (WalletRegistry.member.mpr hit) same

/-- Matching is universal over the witnesses of the payment theorem. No
uniqueness of profile indices or of preimages of an address is presumed. -/
structure Charge (enc : Encoding) (chain : UInt16) (layout : Layout n) (protect : Users)
    (strict : Bool) (network : Bytes) (p : Population) (s : Ledger.State n) (w : Store)
    (steps : List (Step p n)) (bs : List (Batch n)) (ps : List Packet)
    (forms : Codecs) (secrets : Credentials) (raw : Bytes) (order : List (Option Channel))
    (left : List Tagged) (key : AssetKey) (e : LedgerEvent) (u : Iroha.Ledger) (id : Nat) : Prop where
  approved : UserLegs.Approved enc chain layout protect strict network p s w steps bs ps
    forms secrets raw order left key e u
  matchesKey : ∀ b j req, Signer chain p s steps ps forms secrets b j req →
    key.account = owner enc (p.verification j) → p.verification j = p.verification id
  signed : ∃ b ∈ bs, ∃ j req, Signer chain p s steps ps forms secrets b j req ∧
    p.verification j = p.verification id
  active : SignerRoster.shared p (events steps) id = true
  tagged : posted p bs id = true
  profile : p.verification id = EdPublic.derive (p.secret id)
  screened : ∀ out ∈ outputs raw ps order, Protected p id out ∧ SeedIntervals.Safe (p.secret id) out

theorem nonempty (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows) (someEvent : ts ≠ []) :
    bs ≠ [] := by
  cases history with
  | nil => contradiction
  | cons => simp

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))

include history ok hit account in
theorem authorized {flag : Bool} (split : ts = left ++ (flag,e) :: right)
    (prior : Iroha.replay (full left) w.numeric.ledger = .ok u)
    (cost : 0 < debit u key e) :
    flag = true ∧ Charge enc chain layout protect strict network p s w steps bs ps
      forms secrets raw order left key e u id := by
  have policy := WalletScreen.accepted.mp ok
  have active := nonempty history (by simp [split])
  obtain ⟨l,cut,_,atEvent⟩ := (UserLegs.secured history policy.1 active).2.2 _ _ split
  cases Except.ok.inj (prior.symm.trans cut.first.replayed)
  obtain ⟨main,approval⟩ := atEvent _ _ _ rfl key (guard ok hit account) cost
  obtain ⟨b,mem,j,req,ownerEq,signer⟩ := approval.2.1
  have same := matching ok hit signer (ownerEq.symm.trans account)
  refine ⟨main,approval,?_,⟨b,mem,j,req,signer,same⟩,
    SignerRoster.shared_iff.mpr ⟨j,signer.used,same⟩,
    posted_iff.mpr ⟨b,mem,j,_,signer.paid.tag,same⟩,
    (WalletRegistry.valid_iff.mp policy.2.1).1 id (WalletRegistry.member.mpr hit),
    fun _ h => (WalletScreen.guarded history ok h).profiles id hit⟩
  exact fun _ _ _ auth eq => matching ok hit auth (eq.symm.trans account)

include history ok hit account in
theorem free {flag : Bool} (split : ts = left ++ (flag,e) :: right)
    (prior : Iroha.replay (full left) w.numeric.ledger = .ok u)
    (unused : SignerRoster.shared p (events steps) id = false ∨ posted p bs id = false) :
    debit u key e = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro cost
  have bill := (authorized history ok hit account split prior cost).2
  rcases unused with noEvent|noTag
  · simp [bill.active] at noEvent
  · simp [bill.tagged] at noTag

open Lean in
run_elab do
  for name in #[`WalletHistory.posted_iff,
      `WalletHistory.guard,
      `WalletHistory.matching,
      `WalletHistory.nonempty,
      `WalletHistory.authorized,
      `WalletHistory.free] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletHistory

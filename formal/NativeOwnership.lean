/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOwnerRules

/-!
Optional independent permit audit for accounts that allow only the owner's
own signature. The checked wallet may be any definition or balance scope.
Shared vaults with delegated payments can be left outside this policy.
The host identifies the protected accounts, supplies the complete principal
journal and maps ledger account names faithfully to the account codec.
-/
namespace SoraSwap.NativeOwnership

open SignerTimeline (Population Before)
open Ledger (State)
open MultiSigner (Directory Step invocations)
open EffectAudit (Permits batches accept)
open NativeOwnerRules (Encoding owner restrict restrict_iff owner_agree)
open NativeScale (Layout Matches Ready events)
open NativeWallet (paid received volume)
open SignerCommitment.Projection (ed binds)
open Authority.Projection (authority)
open SigningBoundary (Seed)
open Iroha (LedgerEvent AccountId AssetKey)
open AssetAccess (Entry)

variable {n : Nat} {p : Population} {users : Directory} {entries : List Entry}
  {s : State n} {xs : List (Step p n)} {allow : Permits n}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {l f : Iroha.Ledger} {pre post : List LedgerEvent} {e : LedgerEvent}

/-- Filtering can only refuse an existing permit. Preserve even the
    message uniqueness and failed-batch semantics of the original audit. -/
theorem original
    (ok : accept users s xs (restrict p chain enc protect m allow) = true) :
    accept users s xs allow = true := by
  simp only [accept, EffectAudit.replay, Bool.and_eq_true, List.all_eq_true] at ok ⊢
  refine ⟨ok.1, fun x mem => ?_⟩
  have pass := ok.2 x mem
  cases tag : x.tag with
  | none => simp [EffectAudit.permitted, tag] at pass
  | some pair =>
    obtain ⟨k, req⟩ := pair
    simp only [EffectAudit.permitted, tag, Bool.and_eq_true, decide_eq_true_eq] at pass ⊢
    exact ⟨pass.1, (restrict_iff.mp pass.2).1⟩

/-- The prior browser send, controller and the precise operation that
    debited the key. The permit comes from the original unfiltered table.
    Native lookup is required only for comparing the separately read key. -/
def Source (users : Directory) (s : State n) (xs : List (Step p n)) (allow : Permits n)
    (chain : UInt16) (enc : Encoding) (m : Layout n)
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) (key : AssetKey) : Prop :=
  ∃ a x b first o last final k req, ∃ (d : BrowserSubmission.Delivery (p.context k)) (sig : String),
    xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
    Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
    pre = events m (AssetHistory.journal s (invocations a)) ++ first.map m.event ∧
    m.event o = e ∧ post = last.map m.event ++ events m (AssetHistory.journal final (invocations b)) ∧
    x.tag = some (k, req) ∧ allow k req.val = some x.inv.ops ∧
    .send k (.browser d) ∈ MultiSigner.events a ∧ req.val = d.sent.req ∧
    BrowserSubmission.Bound d sig ∧ NativePermits.WireEvidence d ∧
    (∀ i, ¬ Before (MultiSigner.events xs) i (.key k)) ∧
    key.account = owner enc (p.verification k) ∧
    (users k).account = authority chain (p.verification k) ∧
    p.fields k req.val.body "authority" = some (authority chain (p.verification k)) ∧
    d.wire.headers.account = AccountHeader.encode (p.verification k).val ∧
    (∀ other borrowed, d.exchange.keyBound =
      binds AccountHeader.blake (I105Readings.Projection.decode other d.exchange.selected) borrowed →
      Authority.Exact d chain other borrowed)

theorem source {key : AssetKey}
    (atEvent : NativePermits.Position entries users s xs
      (restrict p chain enc protect m allow) m l f pre e post)
    (guarded : protect key.account = true) (payment : 0 < paid key e) :
    Source users s xs allow chain enc m pre e post key := by
  obtain ⟨a, x, b, first, o, last, u, v, final, h, j, k, req, cut, _, ops, _, tag, permit, _,
    sent, safe, complete, _, _, _, _, _, before, event, after, _⟩ := atEvent
  obtain ⟨allowed, text, payer⟩ := restrict_iff.mp permit
  have own := payer o (by rw [ops]; simp) key (by rw [event]; exact payment) guarded
  obtain ⟨d, sig, _, seen, same, bound, wire, selected, _⟩ := sent
  have actor : d.input.prep.raw.scope.account = authority chain (p.verification k) := by
    rw [same] at text
    exact Option.some.inj (bound.authority.symm.trans text)
  exact ⟨a, x, b, first, o, last, final, k, req, d, sig, cut, ops, complete, before, event,
    after, tag, allowed, seen, same, bound, wire, safe, own,
    selected.symm.trans (bound.selected.trans actor), text, wire.committed,
    fun _ _ verifier => Authority.delivered actor verifier⟩

/-- A positive payment requires a release by a credential with the same
    key or an explicit collision in the two differently framed keys. -/
theorem release {key : AssetKey} {pk : Seed}
    (atEvent : Source users s xs allow chain enc m pre e post key)
    (name : key.account = owner enc pk) :
    ∃ (k : Nat) (d : BrowserSubmission.Delivery (p.context k)),
      .send k (.browser d) ∈ MultiSigner.events xs ∧
      (pk = p.verification k ∨
        SignerCommitment.Collision AccountHeader.blake (ed pk) (ed (p.verification k))) := by
  obtain ⟨a, x, b, _, _, _, _, k, _, d, _, cut, _, _, _, _, _, _, _, seen, _, _, _, _, own, _⟩ :=
    atEvent
  refine ⟨k, d, ?_, owner_agree (name.symm.trans own)⟩
  rw [cut, MultiSigner.events, List.filterMap_append]
  exact List.mem_append_left _ seen

/-- Silence refers to all browser releases by the owner's public key,
    even if several credential indices use that same key. -/
def Silent (xs : List (Step p n)) (pk : Seed) : Prop :=
  ∀ k (d : BrowserSubmission.Delivery (p.context k)), .send k (.browser d) ∈ MultiSigner.events xs →
    pk ≠ p.verification k

def Collision (xs : List (Step p n)) (pk : Seed) : Prop :=
  ∃ (k : Nat) (d : BrowserSubmission.Delivery (p.context k)), .send k (.browser d) ∈ MultiSigner.events xs ∧
    SignerCommitment.Collision AccountHeader.blake (ed pk) (ed (p.verification k))

/-- Exact credits remain available. The statement excludes gross debits,
    including burns, self-transfers and payments followed by refunds. -/
def Untouched (es : List LedgerEvent) (l f : Iroha.Ledger) (id : AccountId) : Prop :=
  ∀ key : AssetKey, key.account = id →
    volume (paid key) es = 0 ∧ f.amount key = l.amount key + volume (received key) es

theorem silent {pk : Seed}
    (report : NativePermits.Report entries users s xs (restrict p chain enc protect m allow) m l f)
    (guarded : protect (owner enc pk) = true) (quiet : Silent xs pk) :
    Untouched (events m (AssetHistory.journal s (invocations xs))) l f (owner enc pk) ∨
    Collision xs pk := by
  by_cases collision : Collision xs pk
  · exact .inr collision
  left
  intro key named
  have guard : protect key.account = true := by rw [named]; exact guarded
  let es := events m (AssetHistory.journal s (invocations xs))
  have zero : ∀ e ∈ es, paid key e = 0 := by
    intro event mem
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨pre, post, cut⟩ := List.append_of_mem mem
    obtain ⟨k, d, seen, eq | clash⟩ :=
      release (source (report.positions _ _ _ cut) guard positive) named
    · exact quiet k d seen eq
    · exact collision ⟨k, d, seen, clash⟩
  have total : volume (paid key) es = 0 := by
    suffices ∀ ys : List LedgerEvent, (∀ e ∈ ys, paid key e = 0) →
        volume (paid key) ys = 0 from this es zero
    intro ys
    induction ys with
    | nil => exact fun _ => rfl
    | cons event ys ih =>
      intro every
      simp only [volume, List.map_cons, List.sum_cons, every event (.head _), Nat.zero_add]
      exact ih fun x h => every x (.tail _ h)
  have flow := (NativeWallet.reconcile report.receipt.replay).allKeys key
  rw [total, Nat.add_zero] at flow
  exact ⟨total, flow⟩

structure Report (entries : List Entry) (users : Directory) (s : State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l f : Iroha.Ledger) : Prop where
  originalAudit : accept users s xs allow = true
  permits : NativePermits.Report entries users s xs (restrict p chain enc protect m allow) m l f
  debit : ∀ pre e post, events m (AssetHistory.journal s (invocations xs)) = pre ++ e :: post →
    ∀ key, protect key.account = true → 0 < paid key e →
      Source users s xs allow chain enc m pre e post key
  unspent : ∀ pk, protect (owner enc pk) = true → Silent xs pk →
    Untouched (events m (AssetHistory.journal s (invocations xs))) l f (owner enc pk) ∨
    Collision xs pk

theorem prefix_conditions {left right : List (Step p n)}
    (mapped : AssetTrace.Mapped entries (invocations (left ++ right)))
    (room : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations (left ++ right)))) :
    AssetTrace.Mapped entries (invocations left) ∧
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations left)) := by
  have split : invocations (left ++ right) = invocations left ++ invocations right :=
    List.filterMap_append
  rw [split] at mapped room
  have recorded : AssetTrace.Mapped entries (invocations left) :=
    fun x mem => mapped x (List.mem_append_left _ mem)
  have budget : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations left)) := by
    rw [ScaleHistory.planned, List.flatMap_append] at room
    refine ⟨fun o h => room.1 o (List.mem_append_left _ h), fun a => ?_⟩
    have h := room.2 a
    rw [LedgerScale.gross_append, ← Nat.add_assoc] at h
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  exact ⟨recorded, budget⟩

/-- Restrict the entire certificate to a prefix of observations and calls.
    A later signature cannot justify an earlier payment. No extra opening
    balance assumption or prefix-specific permit table is needed. -/
theorem at_prefix {left right : List (Step p n)} (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (invocations (left ++ right)))
    (ok : accept users s (left ++ right) (restrict p chain enc protect m allow) = true)
    (start : Matches m s l) (safe : LedgerScale.Safe m.scale s)
    (room : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations (left ++ right))))
    (ready : ∀ row ∈ AssetHistory.journal s (invocations (left ++ right)), Ready m l row.2) :
    ∃ f, Report entries users s left allow chain enc protect m l f := by
  have approvedLeft := EffectAudit.accept_prefix ok
  obtain ⟨recorded, budget⟩ := prefix_conditions mapped room
  have live : ∀ row ∈ AssetHistory.journal s (invocations left), Ready m l row.2 := by
    intro row mem
    apply ready
    rw [← EffectAudit.authorized ok, EffectAudit.append, EffectAudit.expected, List.flatMap_append]
    rw [← EffectAudit.authorized approvedLeft] at mem
    exact List.mem_append_left _ mem
  obtain ⟨f, report⟩ :=
    NativePermits.verified approved users s left _ m l recorded approvedLeft start safe budget live
  exact ⟨f, original approvedLeft, report,
    fun _ _ _ cut _ => source (report.positions _ _ _ cut), fun _ => silent report⟩

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger),
    AssetTrace.Mapped entries (invocations xs) →
    accept users s xs (restrict p chain enc protect m allow) = true →
    Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    (∀ row ∈ AssetHistory.journal s (invocations xs), Ready m l row.2) →
    (∃ f, Report entries users s xs allow chain enc protect m l f) ∧
    ∀ left right, xs = left ++ right →
      ∃ f, Report entries users s left allow chain enc protect m l f

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s xs allow chain enc protect m l mapped ok start safe room ready
  have all : ∀ left right, xs = left ++ right →
      ∃ f, Report entries users s left allow chain enc protect m l f := by
    intro left right split
    subst xs
    exact at_prefix approved mapped ok start safe room ready
  exact ⟨all xs [] (List.append_nil xs).symm, all⟩

end SoraSwap.NativeOwnership

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeOwnership.original, `SoraSwap.NativeOwnership.source,
      `SoraSwap.NativeOwnership.release, `SoraSwap.NativeOwnership.silent,
      `SoraSwap.NativeOwnership.at_prefix, `SoraSwap.NativeOwnership.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked protected wallet debits and the balance of every silent owner"

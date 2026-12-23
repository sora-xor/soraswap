/- SPDX-License-Identifier: Apache-2.0 -/
import NativeActors
import NativeExact

/-!
Optional direct-owner execution policy. A principal event by itself
identifies no actor. Each supplied actor must come from the corresponding
handler execution. A protected payer must be both the signer account
and the executing account. Unprotected vaults may still delegate.
-/
namespace SoraSwap.NativeDirect

open Iroha (AccountId AssetKey LedgerEvent)
open NativeEffects (Segment principal trace)
open NativeActors (Executed)
open NativeHandlerSegments (Segmented)
open NativeOwnerRules (Encoding controls owner)
open NativeWallet (paid)
open NativeScale (Layout Matches)
open Native (Batch)
open NativeRealization (Report)
open NativeExact (Exact)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs Input)
open AssetAccess (Entry)

structure Row where
  actor : AccountId
  segment : Segment

def segments (xs : List Row) := xs.map Row.segment

inductive History : Iroha.Ledger → List Row → Iroha.Ledger → Prop
  | empty (l) : History l [] l
  | cons {l u v a r rows} (first : Executed l a r u) (tail : History u rows v) :
      History l (⟨a,r⟩ :: rows) v

variable {l v : Iroha.Ledger} {rows left right : List Row} {r : Row} {protect : AccountId → Bool}

theorem History.segmented (runs : History l rows v) : Segmented l (segments rows) v := by
  induction runs with
  | empty => exact .empty _
  | cons first _ ih => exact .cons first.grant ih

/-- A batch has an actor list, but its flat ledger trace need not
    determine that list uniquely. -/
theorem identified {es : List LedgerEvent} (run : Batch l es v) :
    ∃ rows, History l rows v ∧ trace (segments rows) = es := by
  obtain ⟨rs,actual,rfl,replayed⟩ := NativeHandlerSegments.batch run
  suffices ∃ rows, History l rows v ∧ segments rows = rs by
    obtain ⟨rows,h,same⟩ := this
    exact ⟨rows,h,congrArg trace same⟩
  clear run replayed
  induction actual with
  | empty => exact ⟨[],.empty _,rfl⟩
  | cons grant _ ih =>
    obtain ⟨a,first⟩ := NativeActors.identify grant
    obtain ⟨tail,later,rfl⟩ := ih
    exact ⟨_,.cons first later,rfl⟩

theorem History.position (runs : History l rows v) (atRow : rows = left ++ r :: right) :
    ∃ x y, History l left x ∧ Executed x r.actor r.segment y ∧ History y right v := by
  subst rows
  induction left generalizing l with
  | nil =>
    cases runs with
    | cons first tail => exact ⟨_,_,.empty _,first,tail⟩
  | cons row left ih =>
    cases runs with
    | cons first tail =>
      obtain ⟨x,y,before,here,after⟩ := ih tail
      exact ⟨_,_,.cons first before,here,after⟩

def direct (protect : AccountId → Bool) (rows : List Row) : Bool :=
  rows.all fun x => controls protect x.actor x.segment.operation

theorem direct_iff : direct protect rows = true ↔
    ∀ x ∈ rows, ∀ k, 0 < paid k x.segment.operation → protect k.account = true → x.actor = k.account := by
  simp only [direct,List.all_eq_true,NativeOwnerRules.controls_iff]
  exact ⟨fun h x mem k pos guard => (h x mem k pos guard).symm,
    fun h x mem k pos guard => (h x mem k pos guard).symm⟩

theorem refused : direct protect rows = false ↔
    ∃ left x right k, rows = left ++ x :: right ∧ 0 < paid k x.segment.operation ∧
      protect k.account = true ∧ x.actor ≠ k.account := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    have pass : direct protect rows = true := by
      apply direct_iff.mpr
      intro x mem k pos guard
      obtain ⟨a,b,cut⟩ := List.append_of_mem mem
      exact Classical.byContradiction (fun ne => none ⟨a,x,b,k,cut,pos,guard,ne⟩)
    rw [pass] at fail
    contradiction
  · rintro ⟨a,x,b,k,rfl,pos,guard,ne⟩
    cases pass : direct protect (a ++ x :: b) with
    | false => rfl
    | true => exact (ne (direct_iff.mp pass x (by simp) k pos guard)).elim

variable {n : Nat} {p q : Population} {users : Directory} {entries : List Entry}
  {s : Ledger.State n} {steps : List (Step p n)} {other : List (Step q n)} {allow : EffectAudit.Permits n}
  {chain : UInt16} {enc : Encoding} {m : Layout n}

def audit (p : Population) (users : Directory) (s : Ledger.State n) (seen : List (Input n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger) (rows : List Row) : Bool :=
  direct protect rows &&
    NativeSignedCheck.audit p users s seen allow chain enc protect m l (segments rows) (fun _ => 0)

theorem independent (verification : p.verification = q.verification)
    (fields : p.fields = q.fields) (hashes : p.sha = q.sha) (seen : inputs steps = inputs other)
    (ledger : NativeEffectPrivacy.Agree (trace (segments rows)) l v) :
    audit p users s (inputs steps) allow chain enc protect m l rows =
    audit q users s (inputs other) allow chain enc protect m v rows := by
  unfold audit
  exact congrArg (direct protect rows && ·)
    (NativeSignedCheck.independent verification fields hashes seen ledger (fun _ _ => rfl))

/-- A specific signed release and a specific authority grant for this
    actor, at the selected principal event's exact position. -/
def Bound (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (m : Layout n)
    (left : List Row) (r : Row) (right : List Row) (before : Iroha.Ledger) (key : AssetKey) : Prop :=
  r.actor = key.account ∧
  NativeOwnership.Source users s steps allow chain enc m (principal (segments left))
    r.segment.operation (principal (segments right)) key ∧
  (∃ c : Native.Principal.Charge, c.actor = r.actor ∧ c.entry.ledger = before ∧
    c.amount = paid key r.segment.operation ∧ Native.Principal.Authorized key c ∧
      Native.Principal.Privileged key c) ∧
  ∃ (k : Nat) (d : BrowserSubmission.Delivery (p.context k)),
    .send k (.browser d) ∈ MultiSigner.events steps ∧ r.actor = owner enc (p.verification k) ∧
    (users k).account = Authority.Projection.authority chain (p.verification k) ∧
    d.wire.headers.account = AccountHeader.encode (p.verification k).val

theorem bound {f : Iroha.Ledger}
    (report : Report entries users s steps allow chain enc protect m l
      (NativeAdmissions.prepared l (trace (segments rows))) f (segments rows) v (fun _ => 0))
    (policy : direct protect rows = true) (runs : History l rows v)
    (atRow : rows = left ++ r :: right) :
    ∃ x y, History l left x ∧ Executed x r.actor r.segment y ∧ History y right v ∧
      ∀ key, 0 < paid key r.segment.operation → protect key.account = true →
        Bound users s steps allow chain enc m left r right x key := by
  obtain ⟨x,y,first,here,last⟩ := runs.position atRow
  refine ⟨x,y,first,here,last,?_⟩
  intro key pos guard
  have actor := direct_iff.mp policy r (by rw [atRow]; simp) key pos guard
  have cut : segments rows = segments left ++ r.segment :: segments right := by
    rw [atRow]
    simp only [segments, List.map_append, List.map_cons]
  have permit := (report.principalPosition _ _ _ cut).2
  have source := NativeOwnership.source permit guard pos
  refine ⟨actor,source,NativeActors.authorized here pos,?_⟩
  obtain ⟨a,x,b,_,_,_,_,k,_,d,_,split,_,_,_,_,_,_,_,seen,_,_,_,_,own,name,_,header,_⟩ := source
  refine ⟨k,d,?_,actor.trans own,name,header⟩
  rw [split,MultiSigner.events,List.filterMap_append]
  exact List.mem_append_left _ seen

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger) (rows : List Row) (v : Iroha.Ledger),
    AssetTrace.Mapped entries (invocations steps) → Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations steps)) →
    History l rows v → audit p users s (inputs steps) allow chain enc protect m l rows = true →
    (∃ f, Exact m s steps l f (segments rows) v) ∧
    ∀ left r right, rows = left ++ r :: right →
      ∃ x y, History l left x ∧ Executed x r.actor r.segment y ∧ History y right v ∧
        ∀ key, 0 < paid key r.segment.operation → protect key.account = true →
          Bound users s steps allow chain enc m left r right x key

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s steps allow chain enc protect m l rows v mapped start safe room runs pass
  obtain ⟨policy,ok⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨f,report,exactPaid⟩ := NativeExact.verified approved users s steps allow chain enc protect
    m l (segments rows) v mapped start safe room runs.segmented ok
  exact ⟨⟨f,exactPaid⟩,fun _ _ _ atRow => bound report policy runs atRow⟩

end SoraSwap.NativeDirect

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeDirect.identified, `SoraSwap.NativeDirect.History.position,
      `SoraSwap.NativeDirect.direct_iff, `SoraSwap.NativeDirect.refused,
      `SoraSwap.NativeDirect.independent, `SoraSwap.NativeDirect.bound,
      `SoraSwap.NativeDirect.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked direct native actor, owner signature and privilege at every protected payment"

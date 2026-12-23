/- SPDX-License-Identifier: Apache-2.0 -/
import NativeInput
import NativeReadSet

/-!
Factor the strict signed audit through a finite local receipt and
verification settings. The receipt is sensitive. Its integrity and
the integrity of each projection are premises of the equivalence.
-/
namespace SoraSwap.NativeDisclosure

open Iroha (AccountId LedgerEvent)
open SignerTimeline (Population)
open SignerAudit (Hashes Decoders Input inputs)
open MultiSigner (Directory Step invocations)
open NativeOwnerRules (Encoding controls owner)
open NativeEffects (Segment trace)
open NativeDirect (Row segments)
open NativeProgram (Call Store Executes)
open NativePolicy (words saleWords)
open NativeScale (Layout Matches)
open EffectAudit (Permits)
open NativeReadSet (Snapshot restore)
open AssetAccess (Entry)

structure Verification where
  verification : Nat → SigningBoundary.Seed
  sha : Hashes
  fields : Decoders

def verifier (p : Population) : Verification := ⟨p.verification,p.sha,p.fields⟩

variable {n : Nat}

def restrict (cfg : Verification) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (allow : Permits n) : Permits n := fun k req => do
  let ops ← allow k req
  let pk := cfg.verification k
  if cfg.fields k req.body "authority" = some (Authority.Projection.authority chain pk) ∧
      ops.all (fun o => controls protect (owner enc pk) (m.event o)) then
    some ops
  else none

theorem restriction (p : Population) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (allow : Permits n) :
    restrict (verifier p) chain enc protect m allow =
      NativeOwnerRules.restrict p chain enc protect m allow := by
  rfl

def payer (protect : AccountId → Bool) : LedgerEvent → Option AccountId
  | .move src _ q | .burn src q =>
    if 0 < q ∧ protect src.account = true then some src.account else none
  | _ => none

structure Posting where
  segment : Segment
  actor : Option AccountId

def hide (protect : AccountId → Bool) (r : Row) : Posting :=
  ⟨r.segment,(payer protect r.segment.operation).map (fun _ => r.actor)⟩

def identified (protect : AccountId → Bool) (x : Posting) :=
  decide (payer protect x.segment.operation = x.actor)

theorem identity (protect : AccountId → Bool) (r : Row) :
    identified protect (hide protect r) = controls protect r.actor r.segment.operation := by
  obtain ⟨a,⟨before,op,after⟩⟩ := r
  cases op <;> try rfl
  all_goals
    rename_i q
    by_cases pos : 0 < q
    · simp [identified,hide,payer,controls,pos]
      split <;> simp_all
    · simp [identified,hide,payer,controls,pos]

theorem hidden (protect : AccountId → Bool) (r : Row) :
    (hide protect r).actor = none ↔
      ∀ key, 0 < NativeWallet.paid key r.segment.operation → protect key.account = false := by
  simp only [hide,Option.map_eq_none_iff]
  cases r.segment.operation <;> simp [payer,NativeWallet.paid]
  all_goals
    constructor
    · intro h k pos
      split at pos
      · rename_i eq
        subst k
        exact h pos
      · contradiction
    · intro h pos
      exact h _ (by simp [pos])

structure Receipt (n : Nat) where
  notices : List (NativeInput.Notice n)
  postings : List Posting
  opening : Snapshot
  registrations : Bool

def capture (s : Ledger.State n) (ys : List (Input n)) (protect : AccountId → Bool)
    (l : Iroha.Ledger) (rs : List Row) (cs : List Call) : Receipt n where
  notices := NativeInput.capture s ys
  postings := rs.map (hide protect)
  opening := NativeReadSet.take (trace (segments rs)) l
  registrations := saleWords (words cs)

def audit (cfg : Verification) (users : Directory) (allow : Permits n) (chain : UInt16)
    (enc : Encoding) (protect : AccountId → Bool) (m : Layout n) (x : Receipt n) : Bool :=
  let permitted := restrict cfg chain enc protect m allow
  let rows := x.postings.map Posting.segment
  let l := restore x.opening
  decide (NativeReadSet.take (trace rows) l = x.opening) &&
    (x.registrations && (x.postings.all (identified protect) &&
      (NativeInput.replay cfg.sha cfg.fields users x.notices permitted &&
        NativeEffectCheck.check l rows (NativeScale.events m
          (NativeInput.journal permitted x.notices)) (fun _ => 0))))

variable {p q : Population} {users : Directory} {s t : Ledger.State n}
  {ys zs : List (Input n)} {allow : Permits n} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {l u : Iroha.Ledger} {rs ss : List Row}
  {cs ts : List Call} {w v : Store} {steps : List (Step p n)}

theorem equivalent (p : Population) (users : Directory) (s : Ledger.State n) (ys : List (Input n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger) (rs : List Row) (cs : List Call) :
    audit (verifier p) users allow chain enc protect m (capture s ys protect l rs cs) =
      NativePolicy.audit p users s ys allow chain enc protect m l rs (words cs) := by
  have actors : (rs.map (hide protect)).all (identified protect) = NativeDirect.direct protect rs := by
    simp only [List.all_map,Function.comp_def,identity,NativeDirect.direct]
  have kept : (rs.map (hide protect)).map Posting.segment = segments rs := by
    rw [List.map_map]; rfl
  simp only [audit,capture,kept,actors,NativeReadSet.roundtrip,decide_true,Bool.true_and,
    NativeInput.replay_eq,NativeInput.journal_eq,restriction]
  rw [NativeReadSet.check]
  rfl

theorem canonical {x : Receipt n} {cfg : Verification}
    (ok : audit cfg users allow chain enc protect m x = true) :
    ∃ source, NativeReadSet.take (trace (x.postings.map Posting.segment)) source = x.opening := by
  exact (NativeReadSet.canonical _ _).mp (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

theorem same_actors (identical : segments rs = segments ss)
    (actors : (rs.map (hide protect)).map Posting.actor = (ss.map (hide protect)).map Posting.actor) :
    rs.map (hide protect) = ss.map (hide protect) := by
  induction rs generalizing ss with
  | nil => cases ss <;> first | rfl | contradiction
  | cons r rs ih =>
    cases ss with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨post,rest⟩ := List.cons.inj identical
      obtain ⟨actor,more⟩ := List.cons.inj actors
      rw [List.map_cons,List.map_cons,ih rest more]
      have eq : hide protect r = hide protect x := by
        change Posting.mk r.segment (hide protect r).actor = Posting.mk x.segment (hide protect x).actor
        rw [post,actor]
      rw [eq]

/-- Changes in secret signing state, uncommitted operation lists, other
    balances and unneeded actors can all occur in the same comparison. -/
theorem independent
    (keys : p.verification = q.verification)
    (fields : p.fields = q.fields) (hashes : p.sha = q.sha)
    (seen : NativeInput.capture s ys = NativeInput.capture t zs)
    (events : segments rs = segments ss)
    (actors : (rs.map (hide protect)).map Posting.actor = (ss.map (hide protect)).map Posting.actor)
    (ledger : NativeEffectPrivacy.Agree (trace (segments rs)) l u)
    (issued : saleWords (words cs) = saleWords (words ts)) :
    NativePolicy.audit p users s ys allow chain enc protect m l rs (words cs) =
      NativePolicy.audit q users t zs allow chain enc protect m u ss (words ts) := by
  rw [← equivalent,← equivalent]
  have settings : verifier p = verifier q := by rw [verifier,verifier,keys,fields,hashes]
  have equal : capture s ys protect l rs cs = capture t zs protect u ss ts := by
    rw [capture,capture,seen,same_actors events actors,(NativeReadSet.iff _ _ _).mp ledger,events,issued]
  rw [settings,equal]

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (v : Store),
    AssetTrace.Mapped entries (invocations steps) → Matches m s w.numeric.ledger →
    NativePolicy.Aligned m s w → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations steps)) →
    Executes w cs rs v →
    audit (verifier p) users allow chain enc protect m
      (capture s (inputs steps) protect w.numeric.ledger rs cs) = true →
    NativePolicy.Result users s steps allow chain enc protect m w cs rs v

theorem verified {entries : List Entry} (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s steps allow chain enc protect m w cs rs v mapped start policies safe room exec pass
  rw [equivalent] at pass
  exact NativePolicy.verified approved users s steps allow chain enc protect m w cs rs v
    mapped start policies safe room exec pass

end SoraSwap.NativeDisclosure

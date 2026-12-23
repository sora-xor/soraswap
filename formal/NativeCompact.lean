/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSlice
import NativePathPosted

/-!
The host verifies registration, actor, request and permit information.
Only after all checks succeed can it produce a record consisting of the
opening read set and the physical rows grouped by nonempty public call.
The smaller verifier checks the ledger and public paths independently.
Its input alone cannot authenticate the host's private decision.
-/
namespace SoraSwap.NativeCompact

open Iroha (LedgerEvent AccountId)
open NativeEffects (Segment trace principal)
open NativeDisclosure (Receipt Verification Posting)
open NativeScale (Layout)
open NativeOwnerRules (Encoding)
open NativeReadSet (Snapshot)
open NativeSlice (Slice Order rows orders cut translate admissible)
open MultiSigner (Directory)
open EffectAudit (Permits)
open AssetPath (Rule)
open NativePath (posted emptyCheck)

structure Record where
  groups : List Slice
  opening : Snapshot

variable {n : Nat} {table : List Rule} {cfg : Verification} {users : Directory}
  {allow : Permits n} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {x : Receipt n} {out : Record}

def physical (x : Receipt n) := x.postings.map Posting.segment
def calls (m : Layout n) (x : Receipt n) := translate m (posted x.notices)

/-- Private intermediate value. Discard it on any failed check. -/
def group (m : Layout n) (x : Receipt n) : Record :=
  ⟨cut (calls m x) (physical x), x.opening⟩

def linked (m : Layout n) (x : Receipt n) : Prop :=
  (calls m x).flatMap Prod.snd = principal (physical x)

def screen (table : List Rule) (cfg : Verification) (users : Directory) (allow : Permits n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n) (x : Receipt n) :=
  let auth := NativeDisclosure.restrict cfg chain enc protect m allow
  x.registrations && x.postings.all (NativeDisclosure.identified protect) &&
    emptyCheck table x.notices && NativeInput.replay cfg.sha cfg.fields users x.notices auth &&
    decide ((calls m x).flatMap Prod.snd = principal (physical x))

def canonical (rs : List Segment) (s : Snapshot) : Bool :=
  decide (NativeReadSet.take (trace rs) (NativeReadSet.restore s) = s)

def inspect (table : List Rule) (out : Record) : Bool :=
  let rs := rows out.groups
  canonical rs out.opening && (orders out.groups).all (admissible table) &&
    NativeEffectCheck.check (NativeReadSet.restore out.opening) rs (principal rs) (fun _ => 0)

/-- The Boolean argument is the local decision on attempted and empty
    invocations. The linked execution theorem supplies this exact test. -/
def produce (table : List Rule) (internal : Bool) (cfg : Verification) (users : Directory)
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (x : Receipt n) : Option Record :=
  if internal && screen table cfg users allow chain enc protect m x then
    (some (group m x)).filter (inspect table)
  else none

theorem permit_events
    (ok : NativeInput.replay cfg.sha cfg.fields users x.notices allow = true) (m : Layout n) :
    NativeScale.events m (NativeInput.journal allow x.notices) =
      (calls m x).flatMap Prod.snd := by
  rw [NativePath.journal (cfg := cfg) ok,NativeSlice.translate_events]
  rfl

theorem agreement (h : linked m x) :
    rows (group m x).groups = physical x ∧ orders (group m x).groups = calls m x :=
  NativeSlice.group _ _ h

theorem inspect_iff (h : linked m x) :
    inspect table (group m x) = true ↔
      canonical (physical x) x.opening = true ∧
      (posted x.notices).all (fun y => AssetPath.matchesRule table y.1 (AssetPath.kinds y.2)) = true ∧
      NativeEffectCheck.check (NativeReadSet.restore x.opening) (physical x)
        (principal (physical x)) (fun _ => 0) = true := by
  obtain ⟨r,o⟩ := agreement h
  simp only [inspect,r,o,calls,NativeSlice.valid table m _ (NativePath.posted_nonempty _),
    Bool.and_eq_true,and_assoc]
  rfl

theorem separated :
    (screen table cfg users allow chain enc protect m x && inspect table (group m x)) =
      NativePath.audit table cfg users allow chain enc protect m x := by
  apply Bool.eq_iff_iff.mpr
  simp only [screen,NativePath.audit,NativeDisclosure.audit,NativePath.split,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨reg,actors⟩,empty⟩,permit⟩,eq⟩,pass⟩
    obtain ⟨start,path,effect⟩ := (inspect_iff eq).mp pass
    refine ⟨⟨empty,path⟩,of_decide_eq_true start,reg,actors,permit,?_⟩
    rw [permit_events (cfg := cfg) permit,eq]
    exact effect
  · rintro ⟨⟨empty,path⟩,start,reg,actors,permit,effect⟩
    rw [permit_events (cfg := cfg) permit] at effect
    have eq : linked m x := (NativeEffectCheck.check_iff.mp effect).2.1
    rw [show (calls m x).flatMap Prod.snd = principal (physical x) from eq] at effect
    exact ⟨⟨⟨⟨⟨reg,actors⟩,empty⟩,permit⟩,eq⟩,(inspect_iff eq).mpr
      ⟨decide_eq_true start,path,effect⟩⟩

variable {host : Bool}

theorem accepted :
    produce table host cfg users allow chain enc protect m x = some out ↔
    (host = true ∧ NativePath.audit table cfg users allow chain enc protect m x = true) ∧
    group m x = out := by
  rw [← separated,produce]
  split <;> simp only [Option.filter_eq_some_iff,Option.some.injEq,Bool.and_eq_true] at *
  · grind
  · grind

theorem decision :
    (produce table host cfg users allow chain enc protect m x).isSome =
      (host && NativePath.audit table cfg users allow chain enc protect m x) := by
  apply Bool.eq_iff_iff.mpr
  simp [Option.isSome_iff_exists,accepted]

theorem contents (ok : produce table host cfg users allow chain enc protect m x = some out) :
    inspect table out = true ∧ rows out.groups = physical x ∧
    orders out.groups = calls m x ∧ out.opening = x.opening := by
  rw [produce] at ok
  split at ok
  · rename_i h
    obtain ⟨eq,check⟩ := Option.filter_eq_some_iff.mp ok
    obtain rfl := Option.some.inj eq
    have linked' : linked m x := by
      unfold linked
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
    exact ⟨check,(agreement linked').1,(agreement linked').2,rfl⟩
  · contradiction

end SoraSwap.NativeCompact

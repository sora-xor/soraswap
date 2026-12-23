/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetFrame

/-! Resolve exact scalar state reads and contract accounts in their own
    call frames. An imported authority is the importing instance's subject
    under the assumed nested-call semantics. -/
namespace SoraSwap.AssetState
open AssetBinding (Binding)
open AssetFrame (Frame locate context address)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetABI (Kind)

inductive Source where
  | account | asset | subject | caller
  deriving DecidableEq, Repr

def Source.kind : Source → Kind
  | .asset => .asset
  | _ => .account

def classify (f : Frame) : Option Source :=
  if f.expr = "context::seiyaku_subject()" then some .subject
  else if (f.expr = "context::authority()" ∨ (f.name,f.expr) ∈ AssetBindings.aliases) ∧
      f.before.any (fun c => decide (c.target ∉ AssetBindings.privateWriters)) then some .caller
  else match AssetBindings.scalars.lookup (f.owner,f.expr) with
    | some .account => some .account
    | some .asset => some .asset
    | _ => none

def select (b : Binding) (slot : String) : Option (Frame × Source) := do
  let f ← locate b slot
  return (f,← classify f)

theorem selected {b : Binding} {slot : String} {f : Frame} {s : Source}
    (ok : select b slot = some (f,s)) : locate b slot = some f ∧ classify f = some s := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hit,_,decl,eq⟩ := ok
  cases eq
  exact ⟨hit,decl⟩

theorem declared {f : Frame} {s : Source} (ok : classify f = some s) :
    match s with
    | .account | .asset => AssetBindings.scalars.lookup (f.owner,f.expr) = some s.kind
    | .subject => f.expr = "context::seiyaku_subject()"
    | .caller => (f.expr = "context::authority()" ∨ (f.name,f.expr) ∈ AssetBindings.aliases) ∧
        ∃ c ∈ f.before, c.target ∉ AssetBindings.privateWriters := by
  unfold classify at ok
  split at ok
  · cases ok; assumption
  · split at ok
    · cases ok; simp_all only [List.any_eq_true,decide_eq_true_eq,and_self]
    · split at ok
      · cases ok; assumption
      · cases ok; assumption
      · contradiction

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {f : Frame}

def read (ρ : Resolution n) (t : Ticket) (f : Frame) (s : Source) :
    Option (Sum (Fin n) Ledger.Asset) := do
  let ctx ← context ρ t f
  match s with
  | .account => (ρ.storage.accountAt ctx.current f.expr).map .inl
  | .asset => (ρ.storage.assetAt ctx.current f.expr).map .inr
  | .subject => (ρ.storage.subject ctx.current).map .inl
  | .caller => (ctx.caller.bind ρ.storage.subject).map .inl

def Reads (ρ : Resolution n) (t : Ticket) (f : Frame) (s : Source)
    (v : Sum (Fin n) Ledger.Asset) : Prop :=
  ∃ ctx, AssetFrame.Route ρ.storage ⟨t.address,none⟩ t.contract f.before ctx ∧
    match s,v with
    | .account,.inl i => ρ.storage.accountAt ctx.current f.expr = some i
    | .asset,.inr a => ρ.storage.assetAt ctx.current f.expr = some a
    | .subject,.inl i => ρ.storage.subject ctx.current = some i
    | .caller,.inl i => ∃ addr, ctx.caller = some addr ∧ ρ.storage.subject addr = some i
    | _,_ => False

theorem read_iff {s : Source} {v : Sum (Fin n) Ledger.Asset} :
    read ρ t f s = some v ↔ Reads ρ t f s v := by
  cases s <;> cases v <;>
    simp [read,Reads,context,← AssetFrame.follow_iff,Option.bind_eq_some_iff,Option.map_eq_some_iff]

theorem unique {s : Source} {v w : Sum (Fin n) Ledger.Asset}
    (left : Reads ρ t f s v) (right : Reads ρ t f s w) : v = w :=
  Option.some.inj ((read_iff.mpr left).symm.trans (read_iff.mpr right))

theorem absent {s : Source} (missing : context ρ t f = none) : read ρ t f s = none := by
  simp [read,missing]

theorem no_outer_fallback {addr : String}
    (root : context ρ t f = some ⟨addr,none⟩) : read ρ t f .caller = none := by
  simp [read,root]

end SoraSwap.AssetState

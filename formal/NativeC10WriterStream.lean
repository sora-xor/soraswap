/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Writer

/-! Apply every writer's metadata and full argument check to the final
concatenation. Rows still need their individual native receipts. -/
namespace SoraSwap.NativeC10WriterStream
open NativeC10Stream (Row Receipt Protected)
open SigningFiles (Bytes)
open CodeC10WriterPrivacy (Safe)
open NativeC10Privacy (View)
open AssetIntent (Ticket)
open AssetSignatures (all)
open ClientEcho (utf8)

def inspect (a : Row) (raw : Bytes) :=
  CodeC10WriterPrivacy.check a.run a.policy.forms a.policy.keys raw &&
  (CodeC10IntervalOutput.signed a.run).any fun (t,_) =>
    t.check a.run.d.network a.run.d.users all

def publish (rows : List Row) :=
  (NativeC10Stream.publish rows).filter fun raw => rows.all fun a => inspect a raw

variable {rows : List Row} {raw : Bytes} {a : Row} {tr : View a.n} {t : Ticket}

theorem accepted :
    publish rows = some raw ↔
      NativeC10Stream.publish rows = some raw ∧ ∀ a ∈ rows, inspect a raw = true := by
  simp [publish,Option.filter_eq_some_iff,List.all_eq_true]

theorem checked {bundle : List AssetAccess.Entry} (abi : AssetABI.Complete bundle all)
    (protectedRow : Protected a t raw) (check : inspect a raw = true) :
    Safe a.codec.profile a.codec.network a.policy.forms a.call.1 a.run t raw := by
  have selection := protectedRow.arguments
  obtain ⟨vs,loaded,typed,hidden⟩ := selection
  simp only [inspect,Bool.and_eq_true,CodeC10IntervalOutput.restored loaded typed,
    Option.any_some,AssetIntent.check_iff] at check
  exact CodeC10WriterPrivacy.safe check.2 abi ⟨vs,loaded,typed,hidden⟩ check.1

theorem complete {bundle : List AssetAccess.Entry} (abi : AssetABI.Complete bundle all)
    (ok : publish rows = some raw) (hit : a ∈ rows) (receipt : Receipt a tr t) :
    Safe a.codec.profile a.codec.network a.policy.forms a.call.1 a.run t raw := by
  obtain ⟨released,every⟩ := accepted.mp ok
  exact checked abi (NativeC10Stream.protectedStream released hit receipt) (every a hit)

theorem omission {p : AssetABI.Param} (hit : a ∈ rows) (receipt : Receipt a tr t)
    (param : p ∈ t.signature.params) (missing : p.key ∉ a.policy.keys) :
    publish rows = none := by
  cases eq : publish rows with
  | none => rfl
  | some bytes =>
    have check := (accepted.mp eq).2 a hit
    obtain ⟨_,_,_,_,_,_,safe⟩ := receipt.stream
    obtain ⟨_,loaded,typed,_⟩ := safe.arguments
    simp [inspect,CodeC10WriterPrivacy.check,CodeC10IntervalOutput.restored loaded typed,
      CodeC10WriterPrivacy.screen,CodeC10WriterInventory.omitted param missing] at check

structure Secured (a : Row) (t : Ticket) (raw : Bytes) : Prop where
  original : Protected a t raw
  full : Safe a.codec.profile a.codec.network a.policy.forms a.call.1 a.run t raw
  secrets : ∀ bs view part, List.IsInfix bs raw → CurlRelease.Reading bs view →
    List.IsInfix part view →
    let key := a.run.p.secret t.key
    PrivateCoverage.Protected key bs ∧
    (∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word part) ∧
    ∀ user pwd, a.policy.credentials.login = some (user,pwd) → pwd ≠ "" →
      ¬ List.IsInfix (utf8 pwd) part

/-- Recheck the same receipt on an arbitrary output stream, including
one assembled in a different order from the receipt publication. -/
theorem channel {bundle : List AssetAccess.Entry} (abi : AssetABI.Complete bundle all)
    (pass : NativeC10Stream.inspect a raw = true) (check : inspect a raw = true)
    (receipt : Receipt a tr t) : Secured a t raw := by
  have row := NativeC10Stream.protectedRow pass receipt
  exact ⟨row,checked abi row check,fun _ _ _ => NativeC10Stream.signerFor row receipt⟩

def Sound :=
  ∀ {rows : List Row} {raw : Bytes}, publish rows = some raw →
    (∀ a ∈ rows, ∀ read ∈ a.policy.reads, read.1 = true) ∧
    CodeC10Slices.captured (rows.flatMap fun a => a.policy.reads) = raw ∧
    ∀ a ∈ rows, ∀ tr t, Receipt a tr t → Secured a t raw

theorem sound {bundle : List AssetAccess.Entry} (abi : AssetABI.Complete bundle all) : Sound := by
  intro rows raw ok
  have old := (accepted.mp ok).1
  obtain ⟨everything,order⟩ := NativeC10Stream.readback old
  refine ⟨everything,order,?_⟩
  intro a hit tr t receipt
  exact ⟨NativeC10Stream.protectedStream old hit receipt,complete abi ok hit receipt,
    fun _ _ _ => NativeC10Stream.signer old hit receipt⟩

end SoraSwap.NativeC10WriterStream

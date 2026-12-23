/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedBridge
import SoraSwap.BridgeDisclosure

/-!
Screen the selected request, return and two authenticated writes together.
Also cover readers who see the request beside just the stored values or
one value. The order and projections are explicit. The check does not
release the private witness, the register trace or unrelated table data.
-/
namespace SoraSwap.BridgeWritePrivacy
open SignerTimeline (Population Event)
open PrincipalAudit (Inputs)
open SettlementPrivacy (Policy)
open PrincipalPrivacy (Selection inspect Protected)
open BrowserSubmission (Delivery)
open CodeC10Region (Store)
open BridgeDisclosure (body bytes events)
open BridgeStorageDelta (Patch record marker)
open KeyedBridge (Block Applied)
open Privacy (Bytes)

variable {pop : Population} {k : Nat} {policy : Policy} {ins : Inputs pop}
  {before after : List (Event pop)} {d : Delivery (pop.context k)} {out : Store}
  {patch : Patch} {block : Block}

/-- Removing paths and the guest result creates different adjacencies.
    The first test includes the request beside the reserve value and the
    two values beside each other. The second skips the reserve value. -/
def direct (a : Selection) (request reserve consumed : Bytes) :=
  inspect a (request ++ (reserve ++ consumed)) && inspect a (request ++ consumed)

def stream (before : List (Event pop)) (k : Nat) (d : Delivery (pop.context k))
    (out : Store) (patch : Patch) (after : List (Event pop)) :=
  before.flatMap body ++ d.sent.wire.body ++ bytes out ++
    patch.lockPath ++ record patch.remaining ++ patch.messagePath ++ marker ++ after.flatMap body

/-- Additional to the delivery check, which covers the stream with
    both writes omitted and establishes population coverage. -/
def check (policy : Policy) (before : List (Event pop)) (k : Nat) (d : Delivery (pop.context k))
    (out : Store) (patch : Patch) (after : List (Event pop)) :=
  inspect policy.toSelection (stream before k d out patch after) &&
    direct policy.toSelection d.sent.wire.body (record patch.remaining) marker

structure ProtectedWrites (policy : Policy) (before : List (Event pop)) (k : Nat)
    (d : Delivery (pop.context k)) (out : Store) (patch : Patch) (after : List (Event pop))
    (block : Block) : Prop where
  reserve : block.final.image patch.lockPath = some (record patch.remaining)
  consumed : block.final.image patch.messagePath = some marker
  joined : Protected policy.toSelection (events before k d after) (stream before k d out patch after)
  together : Protected policy.toSelection (events before k d after)
    (d.sent.wire.body ++ (record patch.remaining ++ marker))
  skipped : Protected policy.toSelection (events before k d after) (d.sent.wire.body ++ marker)

variable {n : Nat} {c : StateCell.Codec} {m : BridgePosted.Manager n}
  {r : AssetInstruction.Resolution n} {p : BridgeRetirement.Permit n} {coin : String}
  {locked : Nat} {db : StatePoint.Store} {proofs : List StatePoint.Proof}
  {j : CodeC10GuestCalls.Invocation} {pre post : KeyedWorld.World}

theorem finalBytes
    (evidence : BridgeStorageAudit.Evidence c m r p coin locked db proofs j patch)
    (applied : Applied pre post block (BridgeStorageTerms.scope c m p coin) db proofs patch)
    (keep : patch.lockPath ∉ KeyedDelta.writes block.back)
    (retain : patch.messagePath ∉ KeyedDelta.writes block.back) :
    block.final.image patch.lockPath = some (record patch.remaining) ∧
    block.final.image patch.messagePath = some marker := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,delta⟩ := evidence
  obtain ⟨reserve,consumed,_⟩ := BridgeStorageDelta.overlay delta block.enter
  rw [applied.exit,KeyedDelta.untouched _ keep,KeyedDelta.untouched _ retain]
  exact ⟨reserve,consumed⟩

theorem checked (screen : BridgeDisclosure.check policy ins before k d out after = true)
    (writes : check policy before k d out patch after = true)
    (evidence : BridgeStorageAudit.Evidence c m r p coin locked db proofs j patch)
    (applied : Applied pre post block (BridgeStorageTerms.scope c m p coin) db proofs patch)
    (keep : patch.lockPath ∉ KeyedDelta.writes block.back)
    (retain : patch.messagePath ∉ KeyedDelta.writes block.back) :
    ProtectedWrites policy before k d out patch after block := by
  obtain ⟨reserve,consumed⟩ := finalBytes evidence applied keep retain
  have covered := SettlementPrivacy.screened (Bool.and_eq_true_iff.mp screen).1
  obtain ⟨joined,more⟩ := Bool.and_eq_true_iff.mp writes
  obtain ⟨both,skip⟩ := Bool.and_eq_true_iff.mp more
  exact ⟨reserve,consumed,PrincipalPrivacy.inspected covered joined,
    PrincipalPrivacy.inspected covered both,PrincipalPrivacy.inspected covered skip⟩

theorem fragment {a : Selection} {es : List (Event pop)} {raw piece : Bytes}
    (safe : Protected a es raw) (inside : List.IsInfix piece raw) : Protected a es piece :=
  fun _ hit => safe _ (hit.trans inside)

theorem records {x y : Bytes} (safe : ProtectedWrites policy before k d out patch after block)
    (reserve : block.final.image patch.lockPath = some x)
    (consumed : block.final.image patch.messagePath = some y) :
    Protected policy.toSelection (events before k d after) (x ++ y) := by
  rw [safe.reserve] at reserve
  rw [safe.consumed] at consumed
  cases reserve
  cases consumed
  exact fragment safe.together List.infix_append_right

theorem stored {path value : Bytes} (safe : ProtectedWrites policy before k d out patch after block)
    (selected : path = patch.lockPath ∨ path = patch.messagePath)
    (read : block.final.image path = some value) :
    Protected policy.toSelection (events before k d after) value ∧
    Protected policy.toSelection (events before k d after) (d.sent.wire.body ++ value) := by
  suffices ok : Protected policy.toSelection (events before k d after) (d.sent.wire.body ++ value) from
    ⟨fragment ok List.infix_append_right,ok⟩
  rcases selected with rfl|rfl
  · rw [safe.reserve] at read
    cases read
    apply fragment safe.together
    rw [← List.append_assoc]
    exact List.infix_append_left
  · rw [safe.consumed] at read
    cases read
    exact safe.skipped

/-- All covered signers and confidential forms remain protected for
    every modelled reading that spans the request and either record. -/
theorem across {path value left right : Bytes}
    (safe : ProtectedWrites policy before k d out patch after block)
    (selected : path = patch.lockPath ∨ path = patch.messagePath)
    (read : block.final.image path = some value)
    (suffix : List.IsSuffix left d.sent.wire.body) (prefixPart : List.IsPrefix right value) :
    Protected policy.toSelection (events before k d after) (left ++ right) := by
  apply fragment (stored safe selected read).2
  obtain ⟨a,tail⟩ := suffix
  obtain ⟨b,head⟩ := prefixPart
  refine ⟨a,b,?_⟩
  simp only [← tail,← head,List.append_assoc]

theorem rejectsKey {path value left right view : Bytes} {i : Nat}
    (screen : BridgeDisclosure.check policy ins before k d out after = true)
    (evidence : BridgeStorageAudit.Evidence c m r p coin locked db proofs j patch)
    (applied : Applied pre post block (BridgeStorageTerms.scope c m p coin) db proofs patch)
    (keep : patch.lockPath ∉ KeyedDelta.writes block.back)
    (retain : patch.messagePath ∉ KeyedDelta.writes block.back)
    (selected : path = patch.lockPath ∨ path = patch.messagePath)
    (read : block.final.image path = some value)
    (suffix : List.IsSuffix left d.sent.wire.body) (prefixPart : List.IsPrefix right value)
    (reading : CurlRelease.Reading (left ++ right) view)
    (covered : CredentialBinding.Uses (events before k d after) i ∨ i ∈ policy.idle)
    (exposed : List.IsInfix (pop.secret i).val view) :
    check policy before k d out patch after = false := by
  apply Bool.eq_false_iff.mpr
  intro writes
  have safe := checked screen writes evidence applied keep retain
  have secure := across safe selected read suffix prefixPart
  have whole : List.IsInfix (left ++ right) (left ++ right) := ⟨[],[],by simp⟩
  exact ((secure _ whole _ reading).1 i covered).1.1 exposed

/-- Synthetic two-byte password "ab". The separate fields and the
    separated stream pass. Omitting the middle field reveals the word.
    The last two cases test each boundary of the three-field stream. -/
theorem splitRejected :
    let a : Selection := ⟨id,⟨id,id,id⟩,⟨none,some ("u","ab"),[]⟩,[],[]⟩
    inspect a [97] = true ∧ inspect a [98] = true ∧ inspect a [45] = true ∧
    inspect a [97,45,98] = true ∧ direct a [97] [45] [98] = false ∧
    direct a [97] [98] [45] = false ∧ direct a [45] [97] [98] = false := by
  decide +kernel

end SoraSwap.BridgeWritePrivacy

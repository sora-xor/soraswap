/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xContinuity
import SoraSwap.SwapPosted
import SoraSwap.CoverPosted
import SoraSwap.VaultPosted
import SoraSwap.AssetAlignment

/-!
A product review needs each approved key's account and the lookup result
for that ticket's address. All other address resolutions can change.
This covers malformed and ambiguous approvals as well as successful
issuance. One person can have several key indices.
-/
namespace SoraSwap.AssetScope
open PostedHistory (Policy Batch lookup)
open AssetPermit (Approval matchesRequest)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetABI (Signature)
open MultiSigner (Directory)
open CanonicalRequest (Bytes Request)

variable {n : Nat} {users other : Directory} {a : Approval n}
  {book : List (Approval n)} {network : Bytes} {ρ : Resolution n}

def Agree (book : List (Approval n)) (users other : Directory) : Prop :=
  ∀ a ∈ book, (users a.ticket.key).account = (other a.ticket.key).account ∧
    (users a.ticket.key).resolve a.ticket.address = (other a.ticket.key).resolve a.ticket.address

theorem compile (same : (users a.ticket.key).account = (other a.ticket.key).account ∧
    (users a.ticket.key).resolve a.ticket.address = (other a.ticket.key).resolve a.ticket.address)
    (network : Bytes) (sigs : List Signature) (ρ : Resolution n) :
    AssetPermit.compile network users sigs ρ a = AssetPermit.compile network other sigs ρ a := by
  simp only [AssetPermit.compile,AssetIntent.Ticket.check,same.1,same.2]
  rfl

theorem permits (same : Agree book users other)
    (network : Bytes) (sigs : List Signature) (ρ : Resolution n) :
    AssetPermit.permits network users sigs ρ book =
      AssetPermit.permits network other sigs ρ book := by
  funext k req
  unfold AssetPermit.permits
  split
  · rename_i b sole
    have mem : b ∈ book.filter (matchesRequest k req) := by rw [sole]; simp
    exact compile (same b (List.mem_filter.mp mem).1) network sigs ρ
  · rfl

theorem approval (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (b : Batch n) :
    lookup ⟨network,users,ρ,book⟩ b = lookup ⟨network,other,ρ,book⟩ b := by
  unfold lookup
  cases b.tag with
  | none => rfl
  | some tag =>
    obtain ⟨k,req⟩ := tag
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i y sole
      have mem : y ∈ book.filter (matchesRequest k req) := by rw [sole]; simp
      simp only [compile (same y (List.mem_filter.mp mem).1)]
    · rfl

theorem reviews (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (sigs : List Signature) (table : List AssetPath.Rule) (fs : List AssetBinding.Function)
    (word : Ticket → List AssetPath.Site) (venue : Ticket → SwapIntent.Venue n)
    (hub : Ticket → N3xIntent.Snapshot n) :
    book.all (AssetAlignment.review network users sigs ρ table fs word) =
      book.all (AssetAlignment.review network other sigs ρ table fs word) ∧
    book.all (SwapIntent.review network users sigs ρ venue) =
      book.all (SwapIntent.review network other sigs ρ venue) ∧
    book.all (N3xIntent.review network users sigs ρ hub) =
      book.all (N3xIntent.review network other sigs ρ hub) := by
  have congruent {f g : Approval n → Bool} (point : ∀ y ∈ book, f y = g y) :
      book.all f = book.all g := by
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    exact ⟨fun h y mem => (point y mem).symm.trans (h y mem),
      fun h y mem => (point y mem).trans (h y mem)⟩
  refine ⟨?_,?_,?_⟩ <;> apply congruent <;> intro y mem
  · simp only [AssetAlignment.review,compile (same y mem)]
  · simp only [SwapIntent.review,SwapIntent.price,compile (same y mem),(same y mem).1]
  · simp only [N3xIntent.review,N3xIntent.price,compile (same y mem),(same y mem).1]

theorem basket (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (h : N3xContinuity.Hub n) :
    N3xContinuity.step ⟨network,users,ρ,book⟩ h = N3xContinuity.step ⟨network,other,ρ,book⟩ h := by
  funext u b
  have look := approval same network ρ b
  simp only [N3xContinuity.step,look]
  cases N3xIntent.route b.name with
  | none => rfl
  | some r =>
    cases eq : lookup ⟨network,other,ρ,book⟩ b with
    | none => rfl
    | some y =>
      obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp eq
      have key := same y issued.record.1
      simp only [Option.bind_eq_bind,Option.bind_some,N3xIntent.price,key.1]

theorem direct (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (pool : SwapPosted.Pool n) (u : SwapHistory.State n) (x : SwapContinuity.Item n) :
    SwapContinuity.step (pool.policy ⟨network,users,ρ,book⟩) u x =
      SwapContinuity.step (pool.policy ⟨network,other,ρ,book⟩) u x := by
  simp only [SwapContinuity.step,SwapPosted.Pool.policy]
  split
  · rename_i y sole
    have mem : y ∈ book.filter (matchesRequest x.key x.request) := by rw [sole]; simp
    have key := same y (List.mem_filter.mp mem).1
    simp only [compile key,SwapIntent.price,key.1]
    rfl
  · rfl

theorem swaps (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (pool : SwapPosted.Pool n) :
    SwapPosted.step ⟨network,users,ρ,book⟩ pool = SwapPosted.step ⟨network,other,ρ,book⟩ pool := by
  funext u b
  simp only [SwapPosted.step,approval same network ρ,direct same network ρ]

theorem cover (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (c : CoverPosted.Manager n) :
    CoverPosted.step ⟨network,users,ρ,book⟩ c = CoverPosted.step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [CoverPosted.step,approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

theorem vault {m : Nat} (same : Agree book users other) (network : Bytes) (ρ : Resolution n)
    (c : VaultPosted.Manager n m) :
    VaultPosted.step ⟨network,users,ρ,book⟩ c = VaultPosted.step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [VaultPosted.step,approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

end SoraSwap.AssetScope

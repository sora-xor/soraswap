/- SPDX-License-Identifier: Apache-2.0 -/
import NativeIntent
import NativeFocus

/-!
For a fixed history only approvals for the exact key and request on a
nonempty posted call can influence the decision. Keep all such matches,
even ambiguous or malformed ones. This projection is private to the checker.
-/
namespace SoraSwap.NativeIntentFocus
open CanonicalRequest (Bytes Accepted)
open AssetABI (Signature)
open AssetInstruction (Resolution)
open AssetPermit (Approval permits matchesRequest)
open NativeInput (Notice)
open NativeDisclosure (Receipt Verification restrict)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeCompact (produce)
open AssetPath (Rule)
open MultiSigner (Directory Call)
open Iroha (AccountId)

variable {n : Nat} {book : List (Approval n)} {ns : List (Notice n)}
  {x : Call n} {k : Nat} {req : Accepted}

def needed (ns : List (Notice n)) (a : Approval n) : Bool :=
  (ns.filterMap Notice.payment).any fun x => match x.tag with
    | some (k,r) => matchesRequest k r.val a
    | none => false

def select (ns : List (Notice n)) (book : List (Approval n)) :=
  book.filter (needed ns)

theorem membership {a : Approval n} :
    a ∈ select ns book ↔ a ∈ book ∧
      ∃ x ∈ ns.filterMap Notice.payment, AssetPermit.Uses a x := by
  rw [select,List.mem_filter,needed,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,mem,h⟩
    cases tag : y.tag with
    | none => simp [tag] at h
    | some pair =>
      obtain ⟨j,r⟩ := pair
      simp only [tag,matchesRequest,decide_eq_true_eq] at h
      exact ⟨y,mem,r,by rw [h.1,tag],h.2⟩
  · rintro ⟨y,mem,r,tag,eq⟩
    exact ⟨y,mem,by simp [tag,matchesRequest,eq]⟩

theorem exact_matches (book : List (Approval n)) (mem : x ∈ ns.filterMap Notice.payment)
    (tag : x.tag = some (k,req)) :
    (select ns book).filter (matchesRequest k req.val) =
      book.filter (matchesRequest k req.val) := by
  rw [select,List.filter_filter]
  apply List.filter_congr
  intro a _
  cases eq : matchesRequest k req.val a with
  | false => rfl
  | true =>
    have hit : needed ns a = true :=
      List.any_eq_true.mpr ⟨x,mem,by rw [tag]; exact eq⟩
    rw [hit]
    rfl

theorem replay (network : Bytes) (users : Directory) (sigs : List Signature)
    (ρ : Resolution n) (book : List (Approval n)) (cfg : Verification)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (ns : List (Notice n)) :
    NativeInput.replay cfg.sha cfg.fields users ns
      (restrict cfg chain enc protect m (permits network users sigs ρ (select ns book))) =
    NativeInput.replay cfg.sha cfg.fields users ns
      (restrict cfg chain enc protect m (permits network users sigs ρ book)) := by
  dsimp only [NativeInput.replay]
  congr 1
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  have atCall (y : Call n) (mem : y ∈ ns.filterMap Notice.payment) :
      EffectAudit.permitted cfg.sha (ns.map Notice.timing)
        (restrict cfg chain enc protect m (permits network users sigs ρ (select ns book))) y =
      EffectAudit.permitted cfg.sha (ns.map Notice.timing)
        (restrict cfg chain enc protect m (permits network users sigs ρ book)) y := by
    unfold EffectAudit.permitted
    cases tag : y.tag with
    | none => rfl
    | some pair =>
      obtain ⟨j,r⟩ := pair
      dsimp only [restrict,permits]
      simp only [exact_matches book mem tag]
      rfl
  exact ⟨fun ok y mem => (atCall y mem).symm.trans (ok y mem),
    fun ok y mem => (atCall y mem).trans (ok y mem)⟩


def Checked (table : List Rule) (sigs : List Signature) : Prop :=
  ∀ {n : Nat} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (book : List (Approval n)) (host : Bool) (cfg : Verification)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (x : Receipt n),
    produce table host cfg users (permits network users sigs ρ (select x.notices book))
      chain enc protect m (NativeFocus.minimize x) =
    produce table host cfg users (permits network users sigs ρ book) chain enc protect m x

theorem verified (table : List Rule) (sigs : List Signature) : Checked table sigs := by
  intro n network users ρ book host cfg chain enc protect m x
  rw [NativeFocus.verified table]
  simp only [produce,NativeCompact.screen,replay]
  rfl

theorem independent {table : List Rule} {sigs : List Signature} {network : Bytes}
    {users : Directory} {ρ : Resolution n} {other : List (Approval n)}
    {host : Bool} {cfg : Verification} {chain : UInt16} {enc : Encoding}
    {protect : AccountId → Bool} {m : Layout n} {x y : Receipt n}
    (history : NativeFocus.minimize x = NativeFocus.minimize y)
    (approvals : select x.notices book = select y.notices other) :
    produce table host cfg users (permits network users sigs ρ book) chain enc protect m x =
    produce table host cfg users (permits network users sigs ρ other) chain enc protect m y := by
  rw [← verified table sigs network users ρ book host cfg chain enc protect m x,
    ← verified table sigs network users ρ other host cfg chain enc protect m y,history,approvals]

end SoraSwap.NativeIntentFocus

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeContinuity
import NativeKeyScope
import SoraSwap.AssetScope

/-!
Sufficient signer settings for a closed receipt.
A profile includes the resolver function. This is a finite list of
observations of functions, not an encoding for publication.
-/
namespace SoraSwap.NativeDirectory
open NativeInput (Notice)
open NativeDisclosure (Receipt Verification)
open NativeFocus (used minimize sufficient payment_key)
open NativeIntentFocus (select)
open MultiSigner (Directory Profile)
open AssetPermit (Approval permits)
open AssetSignatures (all)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPath (Rule Site)
open NativeContinuity (Window audit)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open Iroha (AccountId)
open CanonicalRequest (Bytes)

variable {n : Nat} {ns : List (Notice n)} {k : Nat} {cfg cfg' : Verification}
  {users users' : Directory} {x y : Receipt n} {book other : List (Approval n)}
  {table : List Rule} {fs : List AssetBinding.Function} {host : Bool}
  {network : Bytes} {ρ : Resolution n} {word : Ticket → List Site}
  {window : Window n} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n}

structure Reading where
  profile : Profile
  hash : Bytes → Bytes
  decode : Bytes → Submission.Fields
  verification : Option SigningBoundary.Seed

def tag : Notice n → Option Nat
  | .invoke _ t _ => t.map Prod.fst
  | _ => none

def indices (ns : List (Notice n)) := (ns.filterMap tag).eraseDups

def pays (ns : List (Notice n)) (k : Nat) : Bool :=
  (ns.filterMap Notice.payment).any fun c => c.tag.any (fun pair => decide (pair.1 = k))

def read (ns : List (Notice n)) (cfg : Verification) (users : Directory) (k : Nat) : Reading :=
  ⟨users k,cfg.sha k,cfg.fields k,if pays ns k then some (cfg.verification k) else none⟩

def take (ns : List (Notice n)) (cfg : Verification) (users : Directory) :=
  (indices ns).map fun k => (k,read ns cfg users k)

theorem used_iff : k ∈ indices ns ↔ used ns k = true := by
  rw [indices,List.mem_eraseDups,List.mem_filterMap,used,List.any_eq_true]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  cases y with
  | invoke e t ops =>
    cases t with
    | none => simp [tag]
    | some pair => simp [tag]
  | _ => simp [tag]

theorem pays_iff : pays ns k = true ↔
    ∃ c ∈ ns.filterMap Notice.payment, ∃ req, c.tag = some (k,req) := by
  simp only [pays,List.any_eq_true,Option.any_eq_true,decide_eq_true_eq]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨j,r⟩,eq,rfl⟩
    exact ⟨r,eq⟩
  · rintro ⟨r,eq⟩
    exact ⟨(k,r),eq,rfl⟩

theorem exact (ns : List (Notice n)) (cfg : Verification) (users : Directory) :
    ((take ns cfg users).map Prod.fst).Nodup ∧
    (∀ k, k ∈ (take ns cfg users).map Prod.fst ↔ used ns k = true) ∧
    ∀ k pk, (k,⟨users k,cfg.sha k,cfg.fields k,some pk⟩) ∈ take ns cfg users ↔
      pays ns k = true ∧ pk = cfg.verification k := by
  have keys : (take ns cfg users).map Prod.fst = indices ns := by
    simp [take,Function.comp_def]
  refine ⟨(NativeReadSet.exact_select (ns.filterMap tag) (read ns cfg users)).1,?_,?_⟩
  · rw [keys]
    exact fun _ => used_iff
  intro j pk
  rw [take,List.mem_map]
  constructor
  · rintro ⟨k,mem,eq⟩
    have eq' := Prod.mk.inj eq
    cases eq'.1
    have same := congrArg Reading.verification eq'.2
    dsimp only [read] at same
    split at same
    · exact ⟨by assumption,(Option.some.inj same).symm⟩
    · contradiction
  · rintro ⟨yes,rfl⟩
    obtain ⟨c,mem,req,tagged⟩ := pays_iff.mp yes
    exact ⟨j,used_iff.mpr (payment_key (sufficient ns) mem tagged),by simp only [read,yes,ite_true]⟩

theorem tags (x : Receipt n) : (minimize x).notices.filterMap tag = x.notices.filterMap tag := by
  simp only [minimize,NativeFocus.reduce,NativeFocus.select,List.filterMap_filter]
  congr 1
  funext y
  cases y with
  | invoke => rfl
  | release j _ _ | exposure j =>
    cases h : used x.notices j <;> simp [tag,Notice.timing,SignerAudit.retain,h]

theorem minimize_take (x : Receipt n) (cfg : Verification) (users : Directory) :
    take (minimize x).notices cfg users = take x.notices cfg users := by
  have same : (minimize x).notices.filterMap Notice.payment = x.notices.filterMap Notice.payment :=
    NativeFocus.payments _ _
  simp only [take,indices,tags,read,pays,same]
  rfl

structure Agree (ns : List (Notice n)) (cfg cfg' : Verification) (users users' : Directory) : Prop where
  routing : ∀ k, used ns k = true →
    cfg.sha k = cfg'.sha k ∧ cfg.fields k = cfg'.fields k ∧ users k = users' k
  paying : ∀ k, pays ns k = true → cfg.verification k = cfg'.verification k

theorem agree_iff : take ns cfg users = take ns cfg' users' ↔ Agree ns cfg cfg' users users' := by
  constructor
  · intro eq
    have atKey (j) (active : used ns j = true) :
        read ns cfg users j = read ns cfg' users' j := by
      have hit := List.map_inj_left.mp eq j (used_iff.mpr active)
      exact (Prod.mk.inj hit).2
    constructor
    · intro j active
      have same := atKey j active
      exact ⟨congrArg Reading.hash same,congrArg Reading.decode same,congrArg Reading.profile same⟩
    · intro j yes
      obtain ⟨c,mem,req,tagged⟩ := pays_iff.mp yes
      have same := congrArg Reading.verification (atKey j (payment_key (sufficient ns) mem tagged))
      simpa only [read,yes,ite_true,Option.some.injEq] using same
  · intro h
    apply List.map_congr_left
    intro j mem
    obtain ⟨hash,decode,user⟩ := h.routing j (used_iff.mp mem)
    simp only [read,hash,decode,user]
    split
    · rename_i pay
      rw [h.paying j pay]
    · rfl

theorem selected (same : Agree ns cfg cfg' users users') (book : List (Approval n)) :
    AssetScope.Agree (select ns book) users users' := by
  intro a mem
  obtain ⟨_,c,hit,r,tagged,_⟩ := NativeIntentFocus.membership.mp mem
  have profile := (same.routing _ (payment_key (sufficient ns) hit tagged)).2.2
  rw [profile]
  exact ⟨rfl,rfl⟩

theorem review (same : Agree x.notices cfg cfg' users users') :
    NativeReview.audit table fs host cfg network users ρ word window.venue window.basket
      book chain enc protect m x =
    NativeReview.audit table fs host cfg' network users' ρ word window.venue window.basket
      book chain enc protect m x := by
  have scope := selected same book
  obtain ⟨align,swaps,basket⟩ :=
    AssetScope.reviews scope network ρ all table fs word window.venue window.basket
  have compact : NativeCompact.produce table host cfg users
      (permits network users all ρ (select x.notices book)) chain enc protect m (minimize x) =
      NativeCompact.produce table host cfg' users'
      (permits network users' all ρ (select x.notices book)) chain enc protect m (minimize x) := by
    have kept : Agree (minimize x).notices cfg cfg' users users' := by
      rw [← agree_iff,minimize_take,minimize_take,agree_iff]
      exact same
    apply NativeKeyScope.produce_scope kept.routing
    intro c mem k req tagged
    exact ⟨kept.paying _ (pays_iff.mpr ⟨c,mem,req,tagged⟩),
      by rw [AssetScope.permits scope]⟩
  simp only [NativeReview.audit,NativeSwapIntent.audit,align,swaps,basket,compact]

theorem scope (same : Agree x.notices cfg cfg' users users') :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
      audit table fs host cfg' network users' ρ word window book chain enc protect m x := by
  have kept := selected same book
  have checks : NativeContinuity.check ⟨network,users,ρ,select x.notices book⟩ window x.notices =
      NativeContinuity.check ⟨network,users',ρ,select x.notices book⟩ window x.notices := by
    exact NativeContinuity.scope kept network ρ window x.notices
  simp only [audit,checks,review same]

theorem independent (history : minimize x = minimize y)
    (approvals : select x.notices book = select y.notices other)
    (settings : take x.notices cfg users = take y.notices cfg' users') :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
      audit table fs host cfg' network users' ρ word window other chain enc protect m y := by
  rw [← minimize_take y,← history,minimize_take] at settings
  rw [scope (agree_iff.mp settings),NativeContinuity.independent history approvals]

/-- Only for a fixed, complete, trusted observation. This value still
    contains tagged requests, profile resolvers and physical readings. -/
structure Packet (n : Nat) where
  receipt : Receipt n
  approvals : List (Approval n)
  readings : List (Nat × Reading)

def reduce (cfg : Verification) (users : Directory) (book : List (Approval n)) (x : Receipt n) :
    Packet n :=
  ⟨minimize x,select x.notices book,take x.notices cfg users⟩

/-- Total Lean functions need a value outside their read set. No
    fallback value can influence replay of a packet made by reduce. -/
structure Defaults where
  profile : Profile
  hash : Bytes → Bytes
  decode : Bytes → Submission.Fields
  verification : SigningBoundary.Seed

def restore (pad : Defaults) (rows : List (Nat × Reading)) : Verification where
  verification j := ((rows.lookup j).bind Reading.verification).getD pad.verification
  sha j := ((rows.lookup j).map Reading.hash).getD pad.hash
  fields j := ((rows.lookup j).map Reading.decode).getD pad.decode

def directory (pad : Defaults) (rows : List (Nat × Reading)) : Directory :=
  fun j => ((rows.lookup j).map Reading.profile).getD pad.profile

theorem restored (pad : Defaults) (ns : List (Notice n)) (cfg : Verification)
    (users : Directory) :
    let rows := take ns cfg users
    Agree ns (restore pad rows) cfg (directory pad rows) users := by
  have found (j) (active : used ns j = true) :
      (take ns cfg users).lookup j = some (read ns cfg users j) := by
    have mem := used_iff.mpr active
    rw [indices,List.mem_eraseDups] at mem
    exact (NativeReadSet.lookup (ns.filterMap tag) (read ns cfg users) j).trans (ite_eq_left mem)
  constructor
  · intro j yes
    simp only [restore,directory,found j yes,Option.map_some,Option.getD_some,read,and_self]
  · intro j yes
    obtain ⟨c,mem,req,tagged⟩ := pays_iff.mp yes
    simp only [restore,found j (payment_key (sufficient ns) mem tagged),Option.bind_some,
      read,yes,ite_true,Option.getD_some]

theorem idempotent (x : Receipt n) : minimize (minimize x) = minimize x := by
  have same : used (minimize x).notices = used x.notices := by
    funext j
    rw [Bool.eq_iff_iff,← used_iff,← used_iff]
    rw [indices,tags]
    rfl
  change NativeFocus.reduce (used (minimize x).notices) (minimize x) = minimize x
  rw [same]
  simp only [minimize,NativeFocus.reduce,NativeFocus.select,List.filter_filter,Bool.and_self]

theorem filtered (x : Receipt n) (book : List (Approval n)) :
    select (minimize x).notices (select x.notices book) = select x.notices book := by
  have same : NativeIntentFocus.needed (minimize x).notices = NativeIntentFocus.needed x.notices := by
    funext a
    simp only [NativeIntentFocus.needed,minimize,NativeFocus.reduce,NativeFocus.payments]
  simp only [select,same,List.filter_filter,Bool.and_self]

def replay (table : List Rule) (fs : List AssetBinding.Function) (host : Bool)
    (network : Bytes) (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (pad : Defaults) (packet : Packet n) :=
  audit table fs host (restore pad packet.readings) network (directory pad packet.readings)
    ρ word window packet.approvals chain enc protect m packet.receipt

def Checked (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} (host : Bool) (cfg : Verification) (network : Bytes) (users : Directory)
    (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (book : List (Approval n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (x : Receipt n) (pad : Defaults),
    replay table fs host network ρ word window chain enc protect m pad (reduce cfg users book x) =
      audit table fs host cfg network users ρ word window book chain enc protect m x

theorem verified (table : List Rule) (fs : List AssetBinding.Function) : Checked table fs := by
  intro n host cfg network users ρ word window book chain enc protect m x pad
  exact independent (idempotent x) (filtered x book)
    ((minimize_take x _ _).trans (agree_iff.mpr (restored pad x.notices cfg users)))

end SoraSwap.NativeDirectory

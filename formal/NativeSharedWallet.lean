/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSharedOrder

/-!
A shared request budget for an entire protected balance. Even when
an account identifier might have more than one preimage, compare the
actual public keys of paying profiles in the finite packet. No global
assumption of hash injectivity is required.
-/
namespace SoraSwap.NativeSharedWallet

open NativeOwnerRules (owner Encoding)
open NativeShared (Limit permit within constrained Bounded)
open NativeFinite (Packet)
open NativeDisclosure (Receipt verifier capture)
open NativeWallet (paid volume)
open NativeScale (Layout Matches)
open NativeInput (Notice)
open NativeProgram (Store Call)
open NativeDirect (Row)
open NativeEffects (trace)
open NativeSlice (rows)
open NativeCompact (Record)
open NativeContinuity (Window)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open MultiSigner (Step Directory invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open PostedHistory (posted)
open SharedBudget (gross debit cap selected)
open Iroha (AccountId LedgerEvent AssetKey)
open SigningBoundary (Seed)
open CanonicalRequest (Bytes)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {network : Bytes} {users : Directory}
  {ρ : Resolution n} {word : Ticket → List Site} {window : Window n}
  {book : List (Approval n)} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {out : Record}
  {s : Ledger.State n} {xs : List (Step p n)} {policy : Limit n}
  {x : Receipt n} {keys : List (Nat × Seed)} {k : Nat}

/-- Reject a different paying key with the same account identifier.
    Repeated rows for the very same key are permitted. -/
def unique (enc : Encoding) (key : Seed) (keys : List (Nat × Seed)) :=
  keys.all fun pair => decide (owner enc pair.2 = owner enc key → pair.2 = key)

theorem unique_iff (enc : Encoding) (key : Seed) (keys : List (Nat × Seed)) :
    unique enc key keys = true ↔
      ∀ k q, (k,q) ∈ keys → owner enc q = owner enc key → q = key := by
  simp only [unique,List.all_eq_true,decide_eq_true_eq,Prod.forall]

theorem collision {key : Seed} (failed : unique enc key keys = false) :
    ∃ k q, (k,q) ∈ keys ∧ q ≠ key ∧ owner enc q = owner enc key ∧
      SignerCommitment.Collision AccountHeader.blake
        (SignerCommitment.Projection.ed q) (SignerCommitment.Projection.ed key) := by
  apply Classical.byContradiction
  intro no
  have ok : unique enc key keys = true := by
    rw [unique_iff]
    intro k q member same
    rcases NativeOwnerRules.owner_agree same with eq | coll
    · exact eq
    · apply Classical.byContradiction
      intro diff
      exact no ⟨k,q,member,diff,same,coll⟩
  simp [failed] at ok

def account (m : Layout n) (policy : Limit n) := m.key policy.asset policy.account

def screen (enc : Encoding) (protect : AccountId → Bool) (m : Layout n) (policy : Limit n)
    (packet : Packet n) :=
  protect (account m policy).account &&
  decide ((account m policy).account = owner enc policy.key) &&
  unique enc policy.key packet.settings.verification

theorem retained {cfg : NativeDisclosure.Verification} {a : Approval n}
    (member : a ∈ NativeIntentFocus.select x.notices book) (users : Directory) :
    (a.ticket.key,cfg.verification a.ticket.key) ∈
      (NativeFinite.reduce cfg users book x).settings.verification := by
  let ns := (NativeFocus.minimize x).notices
  obtain ⟨_,call,hit,req,tagged,_⟩ := NativeIntentFocus.membership.mp member
  have paidAt : call ∈ ns.filterMap Notice.payment := by
    dsimp only [ns,NativeFocus.minimize,NativeFocus.reduce]
    rw [NativeFocus.payments]
    exact hit
  have seen := NativeDirectory.used_iff.mpr
    (NativeFocus.payment_key (NativeFocus.sufficient ns) paidAt tagged)
  rw [NativeDirectory.indices,List.mem_eraseDups] at seen
  apply ((NativeReadSet.exact_select (NativeFinite.paying ns) cfg.verification).2 _ _).mpr
  exact ⟨List.mem_filter.mpr ⟨seen,NativeDirectory.pays_iff.mpr ⟨call,paidAt,req,tagged⟩⟩,rfl⟩

theorem paid_eq (m : Layout n) (a : Ledger.Asset) (i : Fin n) (o : Ledger.Op n) :
    paid (m.key a i) (m.event o) = if o.asset = a then Ledger.debit i o.action else 0 := by
  rcases o with ⟨b,act⟩
  by_cases same : a = b <;> cases act <;>
    simp [Layout.event,paid,Ledger.debit,same,Ne.symm]

theorem owner_of_charge {ops : List (Ledger.Op n)} {who : AccountId}
    (guarded : protect (account m policy).account = true)
    (controls : ∀ o ∈ ops, ∀ key, 0 < paid key (m.event o) → protect key.account = true →
      key.account = who)
    (pos : 0 < gross policy.asset policy.account ops) :
    (account m policy).account = who := by
  induction ops with
  | nil => simp [gross] at pos
  | cons o rest ih =>
    by_cases hit : 0 < paid (account m policy) (m.event o)
    · exact controls o List.mem_cons_self _ hit guarded
    apply ih (fun y mem => controls y (List.mem_cons_of_mem _ mem))
    rw [account,paid_eq] at hit
    simp only [gross,List.map_cons,List.sum_cons] at pos ⊢
    omega

theorem selected_charge {b : PostedHistory.Batch n}
    (ok : EffectAudit.accept users s xs (permit (verifier p) network users ρ book
      chain enc protect m x.notices) = true)
    (checked : screen enc protect m policy (NativeFinite.reduce (verifier p) users book x) = true)
    (seen : b ∈ posted s xs) (pos : 0 < gross policy.asset policy.account b.ops) :
    selected p.verification policy.key b = true := by
  obtain ⟨call,member,rfl⟩ := List.mem_map.mp seen
  unfold EffectAudit.accept EffectAudit.replay at ok
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 call member
  cases tag : call.tag with
  | none => simp [EffectAudit.permitted,tag] at pass
  | some pair =>
    obtain ⟨j,r⟩ := pair
    simp only [EffectAudit.permitted,tag,Bool.and_eq_true,decide_eq_true_eq,permit,
      NativeDisclosure.restriction] at pass
    obtain ⟨approved,_,control⟩ := NativeOwnerRules.restrict_iff.mp pass.2
    obtain ⟨a,issued⟩ := AssetPermit.permits_iff.mp approved
    obtain ⟨mem,key,_⟩ := issued.record
    have read := retained (cfg := verifier p) mem users
    rw [key] at read
    simp only [screen,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨guarded,binding⟩,one⟩ := checked
    have same := (owner_of_charge guarded control pos).symm.trans binding
    have equal : p.verification j = policy.key := (unique_iff ..).mp one _ _ read same
    simp [selected,SharedCheck.request,PostedHistory.batch,tag,equal]

theorem all_debits
    (ok : EffectAudit.accept users s xs (permit (verifier p) network users ρ book
      chain enc protect m x.notices) = true)
    (checked : screen enc protect m policy (NativeFinite.reduce (verifier p) users book x) = true) :
    SharedBudget.outside p.verification policy.key policy.asset policy.account (posted s xs) = 0 ∧
    AssetHistory.total policy.asset (Ledger.debit policy.account) (AssetHistory.journal s (invocations xs)) =
      debit p.verification policy.key policy.asset policy.account (posted s xs) := by
  constructor
  · unfold SharedBudget.outside
    have zero : ∀ b ∈ posted s xs, (if selected p.verification policy.key b then 0
        else gross policy.asset policy.account b.ops) = 0 := by
      intro b mem
      by_cases pos : 0 < gross policy.asset policy.account b.ops
      · rw [ite_eq_left (selected_charge ok checked mem pos)]
      · simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt pos)]
    rw [List.map_congr_left zero]
    have zeros (bs : List (PostedHistory.Batch n)) : (bs.map (fun _ => (0 : Nat))).sum = 0 := by
      induction bs <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.zero_add]
    exact zeros _
  · rw [← SharedBudget.total,debit]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b mem
    by_cases pos : 0 < gross policy.asset policy.account b.ops
    · rw [ite_eq_left (selected_charge ok checked mem pos)]
    · simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt pos)]

def Guarded (s : Ledger.State n) (xs : List (Step p n)) (policy : Limit n) :=
  ∀ l r, xs = l ++ r →
    let incoming := AssetHistory.total policy.asset (Ledger.credit policy.account)
      (AssetHistory.journal s (invocations l))
    let opening := s.balance policy.asset policy.account
    let closing := (MultiSigner.ledger s l).balance policy.asset policy.account
    let charged := debit p.verification policy.key policy.asset policy.account (posted s l)
    closing + charged = opening + incoming ∧
    opening + incoming ≤ closing + cap policy.requests policy.amount

theorem guarded
    (ok : EffectAudit.accept users s xs (permit (verifier p) network users ρ book
      chain enc protect m x.notices) = true)
    (checked : screen enc protect m policy (NativeFinite.reduce (verifier p) users book x) = true)
    (bound : Bounded s xs policy) : Guarded s xs policy := by
  intro l r cut
  subst xs
  have none := (all_debits (EffectAudit.accept_prefix ok) checked).1
  have eq := SharedBudget.balance p.verification policy.key policy.asset policy.account s l
  rw [none,Nat.add_zero] at eq
  exact ⟨eq,Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.add_le_add_left (bound l r rfl) _)⟩

structure Physical (m : Layout n) (s : Ledger.State n) (xs : List (Step p n))
    (policy : Limit n) (es : List LedgerEvent) : Prop where
  exactPaid : volume (paid (account m policy)) es =
    debit p.verification policy.key policy.asset policy.account (posted s xs)
  initial : ∀ pre post, es = pre ++ post →
    volume (paid (account m policy)) pre ≤ cap policy.requests policy.amount
  through : ∀ pre e post, es = pre ++ e :: post →
    volume (paid (account m policy)) pre + paid (account m policy) e ≤ cap policy.requests policy.amount

theorem physical {es : List LedgerEvent}
    (ok : EffectAudit.accept users s xs (permit (verifier p) network users ρ book
      chain enc protect m x.notices) = true)
    (checked : screen enc protect m policy (NativeFinite.reduce (verifier p) users book x) = true)
    (bound : Bounded s xs policy)
    (order : es.filter NativePhysicalTrace.relevant =
      NativeScale.events m (AssetHistory.journal s (invocations xs))) :
    Physical m s xs policy es := by
  have eq : volume (paid (account m policy)) (es.filter NativePhysicalTrace.relevant) =
      debit p.verification policy.key policy.asset policy.account (posted s xs) := by
    rw [order,account,(NativeWallet.volumes ..).1]
    exact (all_debits ok checked).2
  have le := Nat.le_trans (Nat.le_of_eq eq) (bound xs [] (List.append_nil xs).symm)
  exact ⟨(NativeSharedOrder.paid_filter _ _).symm.trans eq,
    fun _ _ cut => Nat.le_trans (NativeSharedOrder.paid_prefix _ cut) le,
    fun _ _ _ cut => Nat.le_trans (NativeSharedOrder.paid_cut _ cut) le⟩

/-- Check the selected wallet using only public keys already retained for
    payment verification. Additional limits need not be owner accounts. -/
def review (table : List Rule) (fs : List AssetBinding.Function) (host : Bool)
    (network : Bytes) (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : NativeFinite.Defaults) (policy : Limit n) (others : List (Limit n))
    (packet : Option (Packet n)) :=
  if packet.any (screen enc protect m policy) then
    NativeShared.enforce table fs host network ρ word window chain enc protect m venue hub pad
      (policy :: others) packet
  else none

theorem review_iff {cfg : NativeDisclosure.Verification} {host : Bool}
    {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}
    {pad : NativeFinite.Defaults} {others : List (Limit n)}
    (codec : ∀ i, cfg.fields i = BodyCodec.decode) :
    review table fs host network ρ word window chain enc protect m venue hub pad policy others
        (NativeShared.reduce cfg users book x) = some out ↔
      screen enc protect m policy (NativeFinite.reduce cfg users book x) = true ∧
      constrained table fs host cfg network users ρ word window book chain enc protect m
        (policy :: others) x = some out := by
  rw [review,NativeShared.enforce_eq _ _ _ _ codec]
  unfold NativeShared.reduce
  split
  · rw [Option.any_some]
    split <;> simp_all
  · rename_i failed
    simp [constrained,NativeShared.audit,failed]

def Checked (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record) (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : NativeFinite.Defaults) (policy : Limit n) (others : List (Limit n)),
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    NativeRestart.Chain w cs rs z →
    let host := AssetPath.internal table s (invocations xs)
    let receipt := capture s (inputs xs) protect w.numeric.ledger rs cs
    review table fs host network ρ word window chain enc protect m venue hub pad policy others
      (NativeShared.reduce (verifier p) users book receipt) = some out →
    constrained table fs host (verifier p) network users ρ word window book chain enc protect m
      (policy :: others) receipt = some out ∧
    protect (account m policy).account = true ∧
    (account m policy).account = owner enc policy.key ∧
    Guarded s xs policy ∧ Physical m s xs policy (trace (rows out.groups))

theorem verified (compact : NativeCompact.Checked entries table) (fs : List AssetBinding.Function) :
    Checked table fs := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out
    venue hub pad policy others codec start safe budget exec host receipt yes
  obtain ⟨checked,made⟩ := (review_iff (cfg := verifier p) codec).mp yes
  have order := NativeSharedOrder.order compact start safe budget exec made
  have guard := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1)
  refine ⟨made,guard.1,of_decide_eq_true guard.2,?_⟩
  unfold constrained at made
  split at made
  · rename_i limits
    have ok := NativeShared.accepted made
    have le := NativeShared.bounded ok (List.all_eq_true.mp limits policy List.mem_cons_self)
    have approved := (Bool.and_eq_true_iff.mp ok).2
    exact ⟨guarded (x := receipt) approved checked le,
      physical (x := receipt) approved checked le order⟩
  · contradiction

end SoraSwap.NativeSharedWallet

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFinite
import SoraSwap.SharedBudget

/-!
Public-key preflight on the full trusted capture. A nonpaying index
can expose the same key as a paying one. Reducing the profile directory
first would discard this evidence. A successful preflight requires no
additional fields in the existing private packet.
-/
namespace SoraSwap.NativeShared
open NativeInput (Notice)
open NativeDisclosure (Receipt Verification capture verifier)
open NativeContinuity (Window payments Continuous)
open NativeFinite (Packet Defaults)
open NativeIntentFocus (select)
open AssetIntent (Ticket)
open Iroha (AccountId LedgerEvent)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeOwnerRules (Encoding owner)
open NativeSlice (rows)
open NativeCompact (Record inspect reconstruct)
open MultiSigner (Directory Step invocations ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetInstruction (Resolution)
open AssetPermit (Approval permits)
open CanonicalRequest (Bytes)
open SharedSafety (Coherent Secure Earliest Protected)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {network : Bytes} {users users' : Directory}
  {ρ : Resolution n} {word word' : Ticket → List Site} {window window' : Window n}
  {book other : List (Approval n)} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {host : Bool}
  {cfg cfg' : Verification} {x y : Receipt n} {out : Record}
  {s : Ledger.State n} {xs : List (Step p n)}

def check (cfg : Verification) (ns : List (Notice n)) :=
  SharedCheck.check cfg.verification cfg.sha (ns.map Notice.timing) (payments ns)

theorem actual (s : Ledger.State n) (xs : List (Step p n)) :
    check (verifier p) (NativeInput.capture s (inputs xs)) = SharedCheck.accepted s xs := by
  rw [check,NativeContinuity.actual,SharedCheck.accepted]
  have guards (b : PostedHistory.Batch n) :
      SharedCheck.guard p.verification p.sha
          ((NativeInput.capture s (inputs xs)).map Notice.timing) b =
        SharedCheck.guard p.verification p.sha (inputs xs) b := by
    unfold SharedCheck.guard
    cases b.tag with
    | none => rfl
    | some pair =>
      obtain ⟨k,q⟩ := pair
      exact NativeInput.flags (SharedCheck.safe p.verification p.sha k q) (fun _ => rfl) s (inputs xs)
  simp only [SharedCheck.check,verifier,funext guards]
  rfl

def audit (table : List Rule) (fs : List AssetBinding.Function) (host : Bool) (cfg : Verification)
    (network : Bytes) (users : Directory) (ρ : Resolution n) (word : Ticket → List Site)
    (window : Window n) (book : List (Approval n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (x : Receipt n) : Option Record :=
  if check cfg x.notices then NativeContinuity.audit table fs host cfg network users ρ word window
    book chain enc protect m x else none

def reduce (cfg : Verification) (users : Directory) (book : List (Approval n)) (x : Receipt n) :
    Option (Packet n) :=
  if check cfg x.notices then some (NativeFinite.reduce cfg users book x) else none

theorem packet_iff :
    reduce cfg users book x = reduce cfg' users' other y ↔
    check cfg x.notices = check cfg' y.notices ∧
      (check cfg x.notices = true →
        NativeFocus.minimize x = NativeFocus.minimize y ∧
        select x.notices book = select y.notices other ∧
        NativeFinite.SameReads (NativeFocus.minimize x).notices (select x.notices book)
          cfg cfg' users users') := by
  cases a : check cfg x.notices <;> cases b : check cfg' y.notices <;>
    simp [reduce,a,b,NativeFinite.packet_iff]

def replay (table : List Rule) (fs : List AssetBinding.Function) (host : Bool)
    (network : Bytes) (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : Defaults) (packet : Option (Packet n)) : Option Record :=
  packet.bind fun kept =>
    NativeFinite.replay table fs host network ρ (NativeFinite.path (NativeFinite.paths kept.approvals word))
      (NativeFinite.limited venue hub window) chain enc protect m pad kept

theorem local_replay (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : Defaults) (codec : ∀ k, cfg.fields k = BodyCodec.decode) :
    replay table fs host network ρ word window chain enc protect m venue hub pad
        (reduce cfg users book x) =
      audit table fs host cfg network users ρ word window book chain enc protect m x := by
  unfold replay reduce audit
  split
  · exact NativeFinite.local_replay venue hub pad codec
  · rfl

/-- No private signing material or unused key table is needed downstream.
    Agreement on the preflight result is required before dropping events. -/
theorem independent (pad : Defaults) (venue : Ticket → SwapIntent.Venue n)
    (hub : Ticket → N3xIntent.Snapshot n) (a : ∀ k, cfg.fields k = BodyCodec.decode)
    (b : ∀ k, cfg'.fields k = BodyCodec.decode)
    (same : reduce cfg users book x = reduce cfg' users' other y)
    (sites : ∀ keep, reduce cfg users book x = some keep →
      ∀ item ∈ keep.approvals, word item.ticket = word' item.ticket)
    (prices : NativeFinite.limited venue hub window = NativeFinite.limited venue hub window') :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
    audit table fs host cfg' network users' ρ word' window' other chain enc protect m y := by
  obtain ⟨pass,info⟩ := packet_iff.mp same
  unfold audit
  rw [← pass]
  split
  · rename_i ok
    obtain ⟨history,kept,values⟩ := info ok
    exact NativeFinite.local_independent pad venue hub a b history kept values
      (sites (NativeFinite.reduce cfg users book x) (by simp [reduce,ok])) prices
  · rfl

def permit (cfg : Verification) (network : Bytes) (users : Directory) (ρ : Resolution n)
    (book : List (Approval n)) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (ns : List (Notice n)) :=
  NativeDisclosure.restrict cfg chain enc protect m
    (permits network users AssetSignatures.all ρ (select ns book))

theorem accepted {l : Iroha.Ledger} {rs : List Row} {cs : List Call}
    (made : audit table fs host (verifier p) network users ρ word window book chain enc protect m
      (capture s (inputs xs) protect l rs cs) = some out) :
    SharedSafety.accept users s xs
      (permit (verifier p) network users ρ book chain enc protect m (NativeInput.capture s (inputs xs))) = true := by
  let y := capture s (inputs xs) protect l rs cs
  let rules := permit (verifier p) network users ρ book chain enc protect m y.notices
  unfold audit at made
  split at made
  · rename_i preflight
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(actual s xs).symm.trans preflight,?_⟩
    unfold NativeContinuity.audit NativeReview.audit NativeSwapIntent.audit NativeCompact.produce at made
    dsimp only at made
    split at made <;> try contradiction
    split at made <;> try contradiction
    split at made <;> try contradiction
    split at made <;> try contradiction
    rename_i checked
    have screen := (Bool.and_eq_true_iff.mp checked).2
    have pass : NativeInput.replay p.sha p.fields users (NativeFocus.minimize y).notices rules = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp screen).1).2
    have full := (NativeFocus.replay p.sha p.fields users rules
      (NativeFocus.sufficient y.notices)).symm.trans pass
    exact (NativeInput.replay_eq p.sha p.fields users s (inputs xs) rules).symm.trans full
  · contradiction

/-- The earliest usable signature over all aliases still has the exact
    approved operation, its place in the physical trace, a bound browser
    delivery, and the controller of every protected debit. -/
def Covered (network : Bytes) (users : Directory) (ρ : Resolution n) (kept : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n)
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ l x r first op last t k req, ∃ (a : Approval n), ∃ j d sig,
    xs = l ++ .invoke x :: r ∧ x.inv.ops = first ++ op :: last ∧
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ m.event op = e ∧
    pre.filter relevant = NativeScale.events m (AssetHistory.journal s (invocations l)) ++
      first.map m.event ∧
    post.filter relevant = last.map m.event ++
      NativeScale.events m (AssetHistory.journal t (invocations r)) ∧
    x.tag = some (k,req) ∧ Secure xs l r t k req ∧ Earliest l k req j d ∧
    AssetPermit.Issued network users AssetSignatures.all ρ kept k req.val x.inv.ops a ∧
    AssetPermit.Uses a x ∧ a.ticket.signature.root = x.inv.entry.name ∧
    BrowserSubmission.Bound d sig ∧ NativePermits.WireEvidence d ∧
    a.ticket.address = d.prep.stable.target.address ∧
    a.ticket.method = d.prep.stable.target.entrypoint ∧
    (users k).account = d.prep.raw.scope.account ∧
    AssetPayload.encode a.ticket.args = d.prep.payload ∧
    p.fields j req.val.body "authority" = some (Authority.Projection.authority chain (p.verification j)) ∧
    ∀ key, 0 < NativeWallet.paid key e → protect key.account = true →
      key.account = owner enc (p.verification j)

theorem covered {pre post : List LedgerEvent} {e : LedgerEvent}
    (directory : Coherent (MultiSigner.events xs)) (codec : ∀ i, p.fields i = BodyCodec.decode)
    (ok : SharedCheck.accepted s xs = true)
    (linked : NativeIntent.Linked entries table AssetSignatures.all network users ρ book
      s xs chain enc protect m pre e post) :
    Covered network users ρ book s xs chain enc protect m pre e post := by
  obtain ⟨l,x,r,first,op,last,t,k,req,a,_,_,_,d,sig,
    whereAt,leg,ran,_,_,_,physical,before,after,tag,origin,issued,uses,root,
    _,_,_,_,_,direct,bound,_,address,method,account,payload,_,auth,controller⟩ := linked
  have active : x.inv.ops ≠ [] := by rw [leg]; simp
  have safe := SharedSafety.secure directory ok whereAt ran active tag origin
  obtain ⟨j,b,early⟩ := safe.first
  obtain ⟨proof,who,dst,entry,args,_⟩ := SharedSafety.agreement codec early.1 direct bound
  refine ⟨l,x,r,first,op,last,t,k,req,a,j,b,sig,whereAt,leg,ran,physical,before,after,tag,
    safe,early,issued,uses,root,proof,NativePermits.wire b,address.trans dst.symm,
    method.trans entry.symm,account.trans who.symm,payload.trans args.symm,?_,?_⟩
  · rw [show p.fields j = p.fields k from (codec j).trans (codec k).symm,early.1.2.1]
    exact auth
  · rw [early.1.2.1]
    exact controller

/-- Limits refer to the whole verification key, even if a different
    alias selected each request. The cap counts each request once. -/
structure Limit (n : Nat) where
  key : SigningBoundary.Seed
  asset : Ledger.Asset
  account : Fin n
  requests : List CanonicalRequest.Request
  amount : CanonicalRequest.Request → Nat

def within (cfg : Verification) (network : Bytes) (users : Directory) (ρ : Resolution n)
    (kept : List (Approval n)) (policy : Limit n) :=
  SharedBudget.check cfg.verification policy.key policy.asset policy.account policy.requests
    policy.amount network users AssetSignatures.all ρ kept

def Bounded (s : Ledger.State n) (xs : List (Step p n)) (policy : Limit n) :=
  ∀ l r, xs = l ++ r →
    SharedBudget.debit p.verification policy.key policy.asset policy.account
        (PostedHistory.posted s l) ≤ SharedBudget.cap policy.requests policy.amount

theorem bounded {policy : Limit n} {ns : List (Notice n)}
    (ok : SharedSafety.accept users s xs
      (permit (verifier p) network users ρ book chain enc protect m ns) = true)
    (limits : within (verifier p) network users ρ (select ns book) policy = true) :
    Bounded s xs policy := by
  apply SharedBudget.bound ok
  apply SharedBudget.funded limits
  intro k q ops allowed
  obtain ⟨lines,permitted,check⟩ := Option.bind_eq_some_iff.mp allowed
  dsimp only at check
  split at check
  · cases check; exact permitted
  · contradiction

def projected (pad : Defaults) (network : Bytes) (ρ : Resolution n) (y : Packet n) :=
  within (NativeFinite.restore pad y.settings) network (NativeFinite.directory pad y.settings)
    ρ y.approvals

theorem limit_replay (network : Bytes) (ρ : Resolution n) (book : List (Approval n))
    (x : Receipt n) (pad : Defaults) (codec : ∀ k, cfg.fields k = BodyCodec.decode) :
    projected pad network ρ (NativeFinite.reduce cfg users book x) =
      within cfg network users ρ (select x.notices book) := by
  let packet := NativeFinite.reduce cfg users book x
  have same := NativeFinite.restored (NativeFocus.minimize x).notices (select x.notices book)
    users pad (funext codec)
  have values := NativeFinite.sufficient cfg users book x pad
  funext policy
  unfold projected within SharedBudget.check
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  refine forall_congr' fun a => forall_congr' fun h => ?_
  obtain ⟨_,call,paid,req,tagged,_⟩ := NativeIntentFocus.membership.mp h
  have applies : NativeDirectory.pays (NativeFocus.minimize x).notices a.ticket.key = true := by
    apply NativeDirectory.pays_iff.mpr
    exact ⟨call,by rw [NativeFocus.minimize,NativeFocus.reduce]; dsimp only
                   rw [NativeFocus.payments]; exact paid,req,tagged⟩
  have key : cfg.verification a.ticket.key =
      (NativeFinite.restore pad packet.settings).verification a.ticket.key := same.publicKey _ applies
  have equal := AssetScope.compile (values a h) network AssetSignatures.all ρ
  rw [equal,key]

def constrained (table : List Rule) (fs : List AssetBinding.Function) (host : Bool) (cfg : Verification)
    (network : Bytes) (users : Directory) (ρ : Resolution n) (word : Ticket → List Site)
    (window : Window n) (book : List (Approval n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (limits : List (Limit n)) (x : Receipt n) :=
  if limits.all (within cfg network users ρ (select x.notices book)) then
    audit table fs host cfg network users ρ word window book chain enc protect m x
  else none

def enforce (table : List Rule) (fs : List AssetBinding.Function) (host : Bool)
    (network : Bytes) (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : Defaults) (limits : List (Limit n)) (packet : Option (Packet n)) :=
  if packet.any (fun y => limits.all (projected pad network ρ y)) then
    replay table fs host network ρ word window chain enc protect m venue hub pad packet
  else none

theorem enforce_eq (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : Defaults) (limits : List (Limit n)) (codec : ∀ k, cfg.fields k = BodyCodec.decode) :
    enforce table fs host network ρ word window chain enc protect m venue hub pad limits
        (reduce cfg users book x) =
      constrained table fs host cfg network users ρ word window book chain enc protect m limits x := by
  rw [enforce,constrained,local_replay _ _ _ codec]
  unfold reduce
  split
  · simp only [Option.any_some,limit_replay _ _ _ _ _ codec]
  · rename_i failed
    simp [audit,failed]

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record) (limits : List (Limit n)),
    window.initial s → Coherent (MultiSigner.events xs) →
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m limits
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    let notices := NativeInput.capture s (inputs xs)
    let kept := select notices book
    let allow := permit (verifier p) network users ρ book chain enc protect m notices
    Continuous ⟨network,users,ρ,kept⟩ window s xs ∧
    inspect table out = true ∧ rows out.groups = segments rs ∧
    reconstruct w.numeric.ledger out = .ok z.numeric.ledger ∧
    (∀ policy ∈ limits, Bounded s xs policy) ∧
    (∀ l x r t, xs = l ++ .invoke x :: r →
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
      ∃ k req, x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
        SpendAudit.Origin k l req ∧ Secure xs l r t k req) ∧
    ∀ pre e post, trace (rows out.groups) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧
      NativeIntent.Linked entries table AssetSignatures.all network users ρ
        kept s xs chain enc protect m pre e post ∧
      NativeReview.Position table fs network users ρ word window.venue window.basket
        kept s xs m pre e post ∧ Covered network users ρ kept s xs chain enc protect m pre e post

theorem verified (previous : NativeContinuity.Checked entries table fs) :
    Checked entries table fs := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec matchAt safe budget exec made
  unfold constrained at made
  split at made
  case isFalse => contradiction
  rename_i passed
  have checks := accepted made
  have shared := (Bool.and_eq_true_iff.mp checks).1
  unfold audit at made
  split at made
  · obtain ⟨continuous,inspection,shape,closing,positions⟩ :=
      previous network users ρ word window book s xs chain enc protect m w cs rs z out
        initial codec matchAt safe budget exec made
    refine ⟨continuous,inspection,shape,closing,?_,?_,?_⟩
    · intro policy member
      exact bounded checks (List.all_eq_true.mp passed _ member)
    · intro l x r t loc ran active
      exact SharedSafety.atCall directory checks loc ran active
    · intro pre e post loc relevant
      obtain ⟨physical,link,ordered⟩ := positions pre e post loc relevant
      exact ⟨physical,link,ordered,covered directory codec shared link⟩
  · contradiction

end SoraSwap.NativeShared

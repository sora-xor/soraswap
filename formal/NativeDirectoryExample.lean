/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFinite
import NativeReviewExample

/-!
A nonempty production of the compact record under the additional cover
state check. The signer and handler fixtures are synthetic. The arbitrary
defaults can differ even for the two runs whose results are compared.
-/
namespace SoraSwap.NativeDirectory.Reserve
open NativeIntent.Reserve (approval request resolver compiled forAccount)
open NativeReview.Reserve (word)
open NativeOwnerPayment (users encoding protect history accepted)
open NativeOwnerDelivery (account delivery)
open NativeDisclosure (verifier Receipt)
open NativeDisclosureExample (receipt)
open NativeCompact.Reserve (other exposed)
open NativeScaleExamples (m)
open SignedFunding (config start output root unit)
open PermitFunding (people payment)
open CoverExecution (Controls)
open CoverExecution.Projection (initial)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open NativeContinuity (Window check)

set_option exponentiation.threshold 512

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function} {e : Entry}

def manager (k : Controls 2) : CoverPosted.Manager 2 :=
  ⟨SignedExample.address,config,k,fun _ => 3⟩

def window (k : Controls 2) (v : Ticket → SwapIntent.Venue 2) (h : Ticket → N3xIntent.Snapshot 2) :=
  Window.cover (manager k) (initial start) v h

def policy (e : Entry) : PostedHistory.Policy 2 := ⟨request.network,users,resolver,
  NativeIntentFocus.select (receipt e).notices [approval]⟩

def batch (e : Entry) := PostedHistory.batch (NativeOwnerPayment.request e (accepted delivery))

private theorem single {ns : List (NativeInput.Notice 2)} {a : AssetPermit.Approval 2}
    {x : MultiSigner.Call 2} {k : Nat} {r : CanonicalRequest.Accepted}
    (mem : x ∈ ns.filterMap NativeInput.Notice.payment)
    (tag : x.tag = some (k,r)) (key : a.ticket.key = k) (req : a.ticket.request = r.val) :
    (NativeIntentFocus.select ns [a]).filter (AssetPermit.matchesRequest k r.val) = [a] := by
  rw [NativeIntentFocus.exact_matches [a] mem tag]
  have hit : AssetPermit.matchesRequest k r.val a = true := decide_eq_true ⟨key,req⟩
  rw [List.filter_cons_of_pos hit]
  rfl

private theorem one {ns : List (NativeInput.Notice 2)} {a : AssetPermit.Approval 2}
    {x : MultiSigner.Call 2} {k : Nat} {r : CanonicalRequest.Accepted}
    {net : CanonicalRequest.Bytes} {dir : MultiSigner.Directory} {ρ : AssetInstruction.Resolution 2}
    {ops : List (Ledger.Op 2)} {label : String}
    (mem : x ∈ ns.filterMap NativeInput.Notice.payment)
    (tag : x.tag = some (k,r)) (key : a.ticket.key = k) (req : a.ticket.request = r.val)
    (same : a.ticket.signature.root = label)
    (plan : AssetPermit.compile net dir AssetSignatures.all ρ a = some ops) :
    PostedHistory.lookup ⟨net,dir,ρ,NativeIntentFocus.select ns [a]⟩
      ⟨label,some (k,r.val),ops⟩ = some a := by
  obtain ⟨valid,issued⟩ := AssetPermit.compile_iff.mp plan
  exact PostedHistory.lookup_iff.mpr ⟨k,r.val,rfl,same,single mem tag key req,valid,issued⟩

theorem selected (name : e.name = root) :
    PostedHistory.lookup (policy e) (batch e) = some approval := by
  have mem : NativeInput.eraseAdmission (NativeOwnerPayment.request e (accepted delivery)) ∈
      (receipt e).notices.filterMap NativeInput.Notice.payment := .head _
  have label : approval.ticket.signature.root = e.name := name.symm
  have h := one (r := accepted delivery) (k := 0) (a := approval) (net := request.network)
    (dir := users) (ρ := resolver) (ops := [payment]) (label := e.name) mem rfl rfl rfl label compiled
  change PostedHistory.lookup ⟨request.network,users,resolver,
    NativeIntentFocus.select (receipt e).notices [approval]⟩
    ⟨e.name,some (0,(accepted delivery).val),[payment]⟩ = some approval
  exact h

theorem funded (name : e.name = root) (k : Controls 2) :
    CoverPosted.step (policy e) (manager k) (initial start) (batch e) =
      some {initial start with ledger := output} := by
  have actor : (policy e).resolve.account ((policy e).users approval.ticket.key).account = some 0 := by
    have self (s : String) : (forAccount s).account s = some 0 := by simp [forAccount]
    exact self account
  have amount : (approval.ticket.args.lookup "amount").bind AssetNumber.quantity = some unit := by
    change AssetNumber.quantity "1" = some unit
    decide +kernel
  rw [CoverPosted.fund_step (selected name) name rfl actor amount rfl]
  exact SignedFunding.funded k

theorem passed (name : e.name = root) (k : Controls 2) (v : Ticket → SwapIntent.Venue 2)
    (h : Ticket → N3xIntent.Snapshot 2) :
    check (policy e) (window k v h) (receipt e).notices = true ∧
    NativeContinuity.Continuous (policy e) (window k v h) start (history e delivery) := by
  have allowed : (window k v h).allowed e = true := by
    change (CoverPosted.route e.name).isSome = true
    rw [name]
    rfl
  have pass : check (policy e) (window k v h) (receipt e).notices = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,?_⟩
    · change (true && ((window k v h).allowed e && true)) = true
      rw [allowed]; rfl
    change (PostedHistory.scan (CoverPosted.step (policy e) (manager k)) (initial start)
      [batch e]).isSome = true
    rw [PostedHistory.scan,funded name]
    rfl
  have good : (window k v h).initial start :=
    ⟨CoverExecution.initialized _ SignedFunding.backed,rfl⟩
  exact ⟨pass,NativeContinuity.continuous good pass⟩

def run (table : List Rule) (fs : List AssetBinding.Function) (w : Window 2)
    (pad : Defaults) (x : Receipt 2) :=
  replay table fs true request.network resolver word w 369 encoding protect m pad
    (reduce (verifier people) users [approval] x)

/-- Empty or failed tagged attempts need routing settings but omit the
    verification key unless that signer also made a posted payment. -/
theorem reads (e : Entry) (cfg : NativeDisclosure.Verification) (dir : MultiSigner.Directory) :
    let ns := (receipt e).notices
    take ns cfg dir = [(0,⟨dir 0,cfg.sha 0,cfg.fields 0,some (cfg.verification 0)⟩)] ∧
    take (.invoke e (some (1,accepted delivery)) [] :: ns) cfg dir =
      [(1,⟨dir 1,cfg.sha 1,cfg.fields 1,none⟩),
       (0,⟨dir 0,cfg.sha 0,cfg.fields 0,some (cfg.verification 0)⟩)] := ⟨rfl,rfl⟩

open NativePolicyExample (opening pay rows)
open NativeFunding (payer vault transfer)
open NativeCompact (Record)

def Settlement (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (e : Entry) (out : Record) (k : Controls 2) (v : Ticket → SwapIntent.Venue 2)
    (h : Ticket → N3xIntent.Snapshot 2) : Prop :=
  let xs := history e delivery
  AssetPath.internal table start (MultiSigner.invocations xs) = true ∧
  NativeContinuity.Continuous (policy e) (window k v h) start xs ∧
  ∃ z, NativeRestart.Chain opening [pay] rows z ∧
    z.numeric.ledger.bal payer = none ∧ z.numeric.ledger.bal vault = some unit ∧
    z.numeric.ledger.supply payer.definition = unit ∧
    NativeCompact.reconstruct opening.numeric.ledger out = .ok z.numeric.ledger ∧
    NativePhysical.Located opening [pay] rows z [] transfer [] ∧
    NativeIntent.Linked entries table AssetSignatures.all request.network users resolver
      (NativeIntentFocus.select (NativeInput.capture start (SignerAudit.inputs xs)) [approval]) start xs 369 encoding protect m [] transfer [] ∧
    NativeReview.Position table fs request.network users resolver word (window k v h).venue (window k v h).basket
      (NativeIntentFocus.select (NativeInput.capture start (SignerAudit.inputs xs)) [approval]) start xs m [] transfer []

theorem linked (full : NativeContinuity.Checked entries table fs) (out : Record)
    (k : Controls 2) (v : Ticket → SwapIntent.Venue 2) (h : Ticket → N3xIntent.Snapshot 2)
    (ok : NativeContinuity.audit table fs true (verifier people) request.network users resolver
      word (window k v h) [approval] 369 encoding protect m (receipt e) = some out) :
    Settlement entries table fs e out k v h := by
  obtain ⟨z,exec,debited,credited,supply⟩ := NativePolicyExample.executed
  have chain := NativePhysical.fixed exec
  have host : AssetPath.internal table start (MultiSigner.invocations (history e delivery)) = true := rfl
  have same : MultiSigner.invocations (history e delivery) =
      MultiSigner.invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  have result := full request.network users resolver word (window k v h) [approval] start
    (history e delivery) 369 encoding protect m opening [pay] rows z out
    ⟨CoverExecution.initialized config SignedFunding.backed,rfl⟩ (fun _ => rfl)
    NativeFunding.matches_initial NativeFunding.safe
    (by rw [same]; exact NativeFunding.budget _) chain ok
  obtain ⟨continued,_,groups,closing,each⟩ := result
  have occurrence := each [] transfer [] (by rw [groups]; rfl) (by decide +kernel)
  exact ⟨host,continued,z,chain,debited,credited,supply,closing,occurrence⟩

def finite (table : List Rule) (fs : List AssetBinding.Function) (w : Window 2)
    (pad : NativeFinite.Defaults) (x : Receipt 2) :=
  let packet := NativeFinite.reduce (verifier people) users [approval] x
  NativeFinite.replay table fs true request.network resolver
    (NativeFinite.path (NativeFinite.paths packet.approvals word)) w 369 encoding protect m pad packet

def Outcomes (e : Entry) (out : Record) (f : Receipt 2 → Option Record) : Prop :=
  f (receipt e) = some out ∧ (∀ r, f (other r (receipt e)) = some out) ∧
    f (exposed (receipt e)) = none

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, NativeCompact.inspect table out = true ∧
    ∀ k v h, Settlement entries table fs e out k v h ∧
      (∀ pad, Outcomes e out (run table fs (window k v h) pad)) ∧
      (∀ pad v' h', Outcomes e out (finite table fs (window k v' h') pad))

theorem verified (prior : NativeReview.Reserve.Example entries table fs)
    (full : NativeContinuity.Checked entries table fs) :
    Example entries table fs := by
  obtain ⟨e,mem,name,out,inspected,each⟩ := prior
  refine ⟨e,mem,name,out,inspected,?_⟩
  intro k v h
  obtain ⟨made,_,denied,_⟩ := each v h
  have pass := (passed name k v h).1
  have ok : NativeContinuity.audit table fs true (verifier people) request.network users resolver
      word (window k v h) [approval] 369 encoding protect m (receipt e) = some out := by
    rw [NativeContinuity.audit]
    exact (ite_eq_left pass).trans made
  let audit := NativeContinuity.audit table fs true (verifier people) request.network users resolver
    word (window k v h) [approval] 369 encoding protect m
  have result : Outcomes e out audit := by
    refine ⟨ok,?_,?_⟩
    · intro r
      exact (NativeContinuity.independent (y := receipt e) (other := [approval]) rfl rfl).trans ok
    · unfold audit NativeContinuity.audit
      dsimp only
      split
      · exact denied
      · rfl
  refine ⟨linked full out k v h ok,?_,?_⟩
  · intro pad
    have same : run table fs (window k v h) pad = audit := by
      funext x
      exact NativeDirectory.verified ..
    rw [same]
    exact result
  · intro pad v' h'
    have same : finite table fs (window k v' h') pad = audit := by
      funext x
      exact NativeFinite.local_replay (table := table) (fs := fs) (host := true) (cfg := verifier people)
        (network := request.network) (users := users) (ρ := resolver) (word := word)
        (window := window k v h) (book := [approval]) (chain := 369) (enc := encoding)
        (protect := protect) (m := m) (x := x) v' h' pad (fun _ => rfl)
    rw [same]
    exact result

end SoraSwap.NativeDirectory.Reserve

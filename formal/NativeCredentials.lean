/- SPDX-License-Identifier: Apache-2.0 -/
import NativePortfolioProof
import SoraSwap.CredentialBinding

/-!
Keep a single private verdict alongside the packet stream. Check all
credentials, even for profiles that never pay. This policy needs an
authentic history including password and key exposures. No externally
provided directory-consistency premise is needed for the portfolio.
-/
namespace SoraSwap.NativeCredentials

open CredentialBinding (Derive Confirmed)
open CredentialGuard (allUsers Secure Contains)
open NativePortfolio (Plan)
open NativeSeries (Settings Packet Block packets steps Runs)
open NativePortfolioProof (events)
open NativePhysicalTrace (relevant)
open NativeProgram (Store)
open NativeCompact (Record)
open MultiSigner (Step ledger invocations)
open SignerTimeline (Population)
open Iroha (LedgerEvent)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {d : Settings n} {plans : List (Plan n)} {ps : List (Packet n)} {os : List Record}
  {s : Ledger.State n} {w z : Store} {bs : List (Block p n)}

/-- Each interval can discard the credential check inputs before the
    client processes the next packet. Do not reconstruct this bit from
    the payment packets. Those intentionally omit password exposures. -/
def clean (derive : Derive) (bs : List (Block p n)) :=
  bs.all fun b => CredentialBinding.accept derive (MultiSigner.events b.steps)

def run (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (plans : List (Plan n)) (gate : Bool) (ps : List (Packet n)) :=
  if gate then NativePortfolioProof.run table fs d plans ps else none

theorem clean_eq :
    clean derive bs = CredentialBinding.accept derive (MultiSigner.events (steps bs)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have eq : MultiSigner.events (steps (b :: bs)) =
        MultiSigner.events b.steps ++ MultiSigner.events (steps bs) := by
      simp [steps,MultiSigner.events]
    rw [eq,CredentialBinding.append,← ih]
    rfl

theorem append {more : List (Block p n)} :
    clean derive (bs ++ more) = (clean derive bs && clean derive more) := by
  simp only [clean,List.all_append]

theorem run_iff :
    run table fs d plans (clean derive bs) ps = some os ↔
      Secure allUsers (MultiSigner.events (steps bs)) ∧
      CredentialBinding.Bound derive (MultiSigner.events (steps bs)) ∧
      NativePortfolioProof.run table fs d plans ps = some os := by
  rw [← and_assoc,← CredentialBinding.accept_iff,← clean_eq,run]
  split <;> simp_all

theorem stopped {more : List (Block p n)} (fail : clean derive bs = false) :
    run table fs d plans (clean derive (bs ++ more)) ps = none := by
  rw [append,fail]; rfl

theorem refused (missing : ¬ Secure allUsers (MultiSigner.events (steps bs))) :
    run table fs d plans (clean derive bs) ps = none := by
  cases h : run table fs d plans (clean derive bs) ps with
  | none => rfl
  | some out => exact (missing (run_iff.mp h).1).elim

/-- Bind both signature verification inputs to the source of the earliest
    matching release. Keep the position of the exact principal operation
    and the ordered approval for that invocation. The optional predicate
    lets an audit with private observations certify this same release
    without choosing a second set of existential witnesses. -/
def Authorized (derive : Derive) (d : Settings n) (s : Ledger.State n)
    (bs : List (Block p n)) (pre : List LedgerEvent) (e : LedgerEvent)
    (post : List LedgerEvent)
    (atRead : List (Step p n) → List (Step p n) → Nat → CanonicalRequest.Accepted →
      (j : Nat) → BrowserSubmission.Delivery (p.context j) → Prop :=
        fun _ _ _ _ _ _ => True) : Prop :=
  ∃ l x r first op last t k req j delivery sig prior b later a,
    bs = prior ++ b :: later ∧
    (∃ head tail, pre = NativeSeriesProof.physical prior ++ head ∧
      post = tail ++ NativeSeriesProof.physical later ∧
      NativeEffects.trace (NativeDirect.segments b.rows) = head ++ e :: tail) ∧
    steps bs = l ++ .invoke x :: r ∧
    x.inv.ops = first ++ op :: last ∧ Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧
    d.layout.event op = e ∧
    pre.filter relevant = NativeScale.events d.layout (AssetHistory.journal s (invocations l)) ++
      first.map d.layout.event ∧
    post.filter relevant = last.map d.layout.event ++
      NativeScale.events d.layout (AssetHistory.journal t (invocations r)) ∧
    x.tag = some (k,req) ∧ SharedSafety.Earliest l k req j delivery ∧
    a ∈ b.scope.approvals ∧
    AssetPermit.Issued b.scope.network b.scope.users AssetSignatures.all b.scope.resolve
      (NativeSeriesProof.approvals (ledger s (steps prior)) b) k req.val x.inv.ops a ∧
    AssetPermit.Uses a x ∧ a.ticket.signature.root = x.inv.entry.name ∧
    BrowserSubmission.Bound delivery sig ∧ NativePermits.WireEvidence delivery ∧
    a.ticket.address = delivery.prep.stable.target.address ∧
    a.ticket.method = delivery.prep.stable.target.entrypoint ∧
    (b.scope.users k).account = delivery.prep.raw.scope.account ∧
    AssetPayload.encode a.ticket.args = delivery.prep.payload ∧
    Confirmed derive delivery.sent sig ∧
    p.verification k = derive (p.secret j) ∧
    p.fields j req.val.body "authority" = some (Authority.Projection.authority d.chain (derive (p.secret j))) ∧
    atRead l r k req j delivery ∧
    ∀ key, 0 < NativeWallet.paid key e → d.protect key.account = true →
      key.account = NativeOwnerRules.owner d.encoding (derive (p.secret j))

theorem authorized {pre post : List LedgerEvent} {e : LedgerEvent}
    (cleanRun : CredentialBinding.accept derive (MultiSigner.events (steps bs)) = true)
    (origin : NativeSeriesProof.Origin entries table fs d s w bs z pre e post) :
    Authorized derive d s bs pre e post := by
  obtain ⟨_,left,b,right,head,tail,_,eq,preEq,postEq,occurs,_,_,link⟩ := origin
  obtain ⟨l,x,r,first,op,last,t,k,req,a,j,delivery,sig,loc,leg,ran,atEvent,
    before,after,tag,_,early,issued,uses,root,bound,wire,address,method,account,payload,header,owner⟩ := link
  have hit : SignerTimeline.Event.send j (.browser delivery) ∈ MultiSigner.events (steps bs) := by
    obtain ⟨prior,later,split,_⟩ := early.2
    rw [loc,show MultiSigner.events (l ++ .invoke x :: r) = MultiSigner.events l ++
      MultiSigner.events r by simp [MultiSigner.events],split]
    simp
  have confirm := CredentialBinding.browser cleanRun hit bound
  have pk : p.verification j = derive (p.secret j) := confirm.profile
  have listed : a ∈ b.scope.approvals := by
    have kept : a ∈ NativeSeriesProof.approvals (ledger s (steps left)) b :=
      (List.mem_filter.mp (issued.sole.symm ▸ List.mem_singleton_self a)).1
    exact (NativeIntentFocus.membership.mp kept).1
  refine ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,left,b,right,a,eq,
    ⟨head,tail,preEq,postEq,occurs⟩,loc,
    leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,
    early.1.2.1.symm.trans pk,?_,trivial,?_⟩
  · rw [← pk]; exact header
  · rw [← pk]; exact owner

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) : Prop where
  protectedCredentials : Secure allUsers (MultiSigner.events (steps bs))
  hidden : ∀ i a, Contains p allUsers a → ¬ SharedObserver.Before (MultiSigner.events (steps bs)) i a
  bound : CredentialBinding.Bound derive (MultiSigner.events (steps bs))
  portfolio : NativePortfolioProof.Report entries table fs d plans s w bs z os
  every : ∀ pre e post, events os = pre ++ e :: post → relevant e = true →
    Authorized derive d s bs pre e post

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record),
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    run table fs d plans (clean derive bs) (packets table d s w bs) = some os →
    Report entries table fs derive d plans s w bs z os

theorem verified (full : NativePortfolioProof.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os codec initial safe observed ok
  obtain ⟨protection,binding,decision⟩ := run_iff.mp ok
  have passed := CredentialBinding.accept_iff.mpr ⟨protection,binding⟩
  have checked := full d plans s w bs z os (CredentialBinding.coherent passed)
    codec initial safe observed decision
  refine ⟨protection,CredentialGuard.hidden_iff.mp protection,binding,checked,?_⟩
  intro pre e post loc rel
  obtain ⟨a,hit⟩ := List.exists_mem_of_ne_nil plans checked.nonempty
  exact authorized passed ((checked.each a hit).every pre e post loc rel)

end SoraSwap.NativeCredentials

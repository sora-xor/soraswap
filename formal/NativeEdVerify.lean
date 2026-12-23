/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdPayment
import SoraSwap.EdDelivery

/-!
Verify the delivered signature bytes before releasing private payment
results. Preserve the occurrence, read and funding witnesses from the
checked history. The new check needs only the public projection.
-/
namespace SoraSwap.NativeEdVerify
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open SignerTimeline (Population)
open MultiSigner (Step)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}


def passed (xs : List (Observation p)) := EdDelivery.accept (xs.map PrivateHistory.event)

def output (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) :=
  if passed xs then NativePrivateHistory.output table fs derive d plans s w bs xs else none

theorem output_iff :
    output table fs d plans s w bs xs = some os ↔
      passed xs = true ∧ NativePrivateHistory.output table fs derive d plans s w bs xs = some os := by
  unfold output
  split <;> simp_all

theorem refused (bad : passed xs = false) (more : List (Observation p)) :
    output table fs d plans s w bs (xs ++ more) = none := by
  have stop : passed (xs ++ more) = false := by
    rw [passed,List.map_append,EdDelivery.persists bad]
  rw [output,stop]
  rfl

def Read (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p))
    (pre : List LedgerEvent) (e : LedgerEvent) (l r : List (Step p n))
    (k : Nat) (req : CanonicalRequest.Accepted) (j : Nat)
    (delivery : BrowserSubmission.Delivery (p.context j)) :=
  NativeEdPayment.Read d plans s bs xs pre e l r k req j delivery ∧
  ∀ sig, BrowserSubmission.Bound delivery sig → EdDelivery.Bound delivery.sent sig

theorem at_event (ok : EdDelivery.accept (MultiSigner.events (steps bs)) = true)
    (proof : NativeCredentials.Authorized derive d s bs pre e post
      (NativeEdPayment.Read d plans s bs xs pre e)) :
    NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e) := by
  obtain ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,via,owner⟩ :=
    proof
  refine ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,⟨via,?_⟩,owner⟩
  have hit : SignerTimeline.Event.send j (.browser delivery) ∈ MultiSigner.events (steps bs) := by
    obtain ⟨u,v,split,_⟩ := early.2
    rw [loc,show MultiSigner.events (l ++ .invoke x :: r) = MultiSigner.events l ++
      MultiSigner.events r by simp [MultiSigner.events],split]
    simp
  intro text sent
  exact EdDelivery.browser ok hit (CredentialBinding.confirmed confirm.profile sent.evidence)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p)) : Prop where
  payment : NativeEdPayment.Report entries table fs d plans s w bs z os xs
  all : EdDelivery.accept (MultiSigner.events (steps bs)) = true
  every : ∀ pre e post, events os = pre ++ e :: post → relevant e = true →
    NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e)
  threshold : ∀ a ∈ plans, ∀ c, 0 < (NativeFundingPeak.summary d.layout os c).need →
    ∃ pre e post, NativeFundingPeak.Witness entries table fs (NativePortfolio.select d a)
      s w bs z os c pre e post ∧
      NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store)
    (os : List Record) (xs : List (Observation p)), Linked derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    output table fs d plans s w bs xs = some os →
    Report entries table fs d plans s w bs z os xs

theorem verified (full : NativeEdPayment.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs seen codec initial safe runs ok
  obtain ⟨valid,accepted⟩ := output_iff.mp ok
  rw [passed,seen.order] at valid
  have audit := full d plans s w bs z os xs seen codec initial safe runs accepted
  refine ⟨audit,valid,fun _ _ _ loc pos => at_event valid (audit.every _ _ _ loc pos),?_⟩
  intro a listed c pos
  obtain ⟨pre,e,post,pk,auth⟩ := audit.threshold a listed c pos
  exact ⟨pre,e,post,pk,at_event valid auth⟩

end SoraSwap.NativeEdVerify

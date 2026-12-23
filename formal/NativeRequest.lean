/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdRelease
import SoraSwap.PaymentHeaders
import SoraSwap.ArgumentVerifier

/-!
Check the canonical argument, transaction payload and HTTP body digests
for every submitted call before releasing records.
The chosen approval, earliest delivery, signer read and funding witness
stay at the very same event position.
-/
namespace SoraSwap.NativeRequest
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

open NativePrivateRelease (Inspection)
open InlineEnrollment (Provided)
open NativeInlineRelease (scanned extra)
open NativeCredentialPrivacy (history unpack pack)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : Inspection}

def passed (xs : List (Observation p)) :=
  RequestDigests.accept (xs.map PrivateHistory.event) &&
    ArgumentDelivery.accept (xs.map PrivateHistory.event)

def release (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) :=
  if passed xs then NativeEdRelease.release table fs d plans s w bs xs a else none

theorem release_iff :
    release table fs d plans s w bs xs a = some os ↔
      passed xs = true ∧ NativeEdRelease.release table fs d plans s w bs xs a = some os := by
  unfold release
  split <;> simp_all

theorem exact_release (inputs : Provided derive a.credentials xs) :
    release table fs d plans s w bs xs a = some os ↔
      passed xs = true ∧ NativeEdVerify.output table fs d plans s w bs xs = some os ∧
        extra p a = true ∧ scanned a = true := by
  rw [release_iff,NativeEdRelease.exact_release inputs]

theorem refused (bad : passed xs = false) (more : List (Observation p)) :
    release table fs d plans s w bs (xs ++ more) a = none := by
  have stop : passed (xs ++ more) = false := by
    rw [passed,List.map_append,RequestDigests.append,ArgumentDelivery.append]
    unfold passed at bad
    simp only [Bool.and_eq_false_iff] at bad ⊢
    exact bad.imp Or.inl Or.inl
  rw [release,stop]
  rfl

theorem recovered (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release table fs d plans s w bs xs a = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os :=
  NativeEdRelease.recovered seen codec (release_iff.mp ok).2

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {c : Settings m} {more : List (Plan m)} {t : Ledger.State m} {u : Store}
    {cs : List (Block q m)} {ys : List (Observation q)} {b : Inspection}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive bs xs) (two : Linked derive cs ys) :
    let x := release table fs d plans s w bs xs a
    let y := release tbl gs c more t u cs ys b
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true → history d s w bs = history c t u cs) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

def Read (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p))
    (pre : List LedgerEvent) (e : LedgerEvent) (l r : List (Step p n))
    (k : Nat) (req : CanonicalRequest.Accepted) (j : Nat)
    (delivery : BrowserSubmission.Delivery (p.context j)) :=
  NativeEdVerify.Read d plans s bs xs pre e l r k req j delivery ∧
  ArgumentDelivery.browser delivery = true ∧
  ∀ sig, BrowserSubmission.Bound delivery sig → RequestDigests.Verified delivery.sent sig

theorem at_event (ok : RequestDigests.accept (MultiSigner.events (steps bs)) = true)
    (args : ArgumentDelivery.accept (MultiSigner.events (steps bs)) = true)
    (proof : NativeCredentials.Authorized derive d s bs pre e post
      (NativeEdVerify.Read d plans s bs xs pre e)) :
    NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e) := by
  obtain ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,via,owner⟩ :=
    proof
  refine ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,⟨via,ArgumentDelivery.browser_ok args (PaymentHeaders.earliest loc early).1,?_⟩,owner⟩
  have hit := (PaymentHeaders.earliest loc early).1
  intro text sent
  exact RequestDigests.browser ok hit (via.2 text sent)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p)) (a : Inspection) : Prop where
  released : release table fs d plans s w bs xs a = some os
  payment : NativeEdRelease.Report entries table fs d plans s w bs z os xs a
  arguments : ArgumentDelivery.All (MultiSigner.events (steps bs))
  all : RequestDigests.All (MultiSigner.events (steps bs))
  pairs : RequestPairs.Compared (MultiSigner.events (steps bs))
  headers : PaymentHeaders.Ordered s (steps bs)
  every : ∀ pre e post, events os = pre ++ e :: post → relevant e = true →
    NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e)
  threshold : ∀ a ∈ plans, ∀ c, 0 < (NativeFundingPeak.summary d.layout os c).need →
    ∃ pre e post, NativeFundingPeak.Witness entries table fs (NativePortfolio.select d a)
      s w bs z os c pre e post ∧
      NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e)

theorem strengthen (passedAll : passed xs = true)
    (seen : Linked derive bs xs)
    (prior : NativeEdRelease.Report entries table fs d plans s w bs z os xs a) :
    Report entries table fs d plans s w bs z os xs a := by
  have issued := release_iff.mpr ⟨passedAll,prior.released⟩
  rw [passed,seen.order] at passedAll
  obtain ⟨hashes,args⟩ := Bool.and_eq_true_iff.mp passedAll
  have keys := prior.signed.payment.signed.payment.history.credentials.bound
  have checked := RequestDigests.all hashes prior.signed.all keys
  refine ⟨issued,prior,ArgumentDelivery.all args,checked,RequestPairs.within checked,
    PaymentHeaders.ordered prior.signed.payment.history checked,fun _ _ _ pos yes =>
    at_event hashes args (prior.signed.every _ _ _ pos yes),?_⟩
  intro plan inside c need
  obtain ⟨pre,e,post,high,auth⟩ := prior.signed.threshold plan inside c need
  exact ⟨pre,e,post,high,at_event hashes args auth⟩

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection), Linked derive bs xs →
    Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    release table fs d plans s w bs xs a = some os →
    Report entries table fs d plans s w bs z os xs a

theorem verified (prior : NativeEdRelease.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs a seen inputs codec initial safe runs ok
  obtain ⟨hashes,output,extras,files⟩ := (exact_release inputs).mp ok
  exact strengthen hashes seen
    (prior d plans s w bs z os xs a seen inputs codec initial safe runs output extras files)

end SoraSwap.NativeRequest

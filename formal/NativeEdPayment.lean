/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFundingReport
import SoraSwap.EdHistory

/-!
Specialize the private payment and funding checks to concrete Ed25519
public keys. Retain the authorization witness at the same occurrence
as the recorded signer material, including identical repeated records.
-/
namespace SoraSwap.NativeEdPayment
open EdPublic (derive)
open EdBinding (Key)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked output)
open NativePrivatePayment (Via)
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

def Read (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p))
    (pre : List LedgerEvent) (e : LedgerEvent) (l r : List (Step p n))
    (k : Nat) (req : CanonicalRequest.Accepted) (j : Nat)
    (delivery : BrowserSubmission.Delivery (p.context j)) :=
  Via derive d plans s bs xs pre e l r k req j delivery ∧
  ∃ i material,
    PrivateReplay.FromRead s (steps bs) l.length i ∧
    PrivateAuthority.Checked derive xs i j delivery req d.chain material ∧
    PrivateRecord.Nonzero (p.secret j) ∧
    Key (p.secret j) material.publicKey ∧ Key (p.secret k) (p.verification k) ∧
    (∀ other, EdPublic.Conforms other material.publicKey ↔
      EdBytes.scalar other = EdBytes.scalar (p.secret j))

theorem at_event
    (payment : NativePrivatePayment.Report entries table fs derive d plans s w bs z os xs)
    (cut : events os = pre ++ e :: post) (positive : relevant e = true) :
    NativeCredentials.Authorized derive d s bs pre e post (Read d plans s bs xs pre e) := by
  obtain ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,via,owner⟩ :=
    payment.every pre e post cut positive
  refine ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,⟨via,?_⟩,owner⟩
  obtain ⟨left,right,material,_,_,_,selected,same,_,source,_⟩ := via
  refine ⟨left.length,material,source,selected,PrivateSelection.positive selected.selected,
    EdBinding.key.mpr selected.pair,EdBinding.key.mpr ?_,?_⟩
  · rw [same,pk]
  · intro other
    rw [EdPublic.conforms,selected.pair,EdPublic.same]

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p)) : Prop where
  signed : NativeFundingReport.Signed entries table fs derive d plans s w bs z os xs
  history : EdHistory.Report s (steps bs)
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
    output table fs derive d plans s w bs xs = some os →
    Report entries table fs d plans s w bs z os xs

theorem verified (full : NativeFundingReport.Private entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs seen codec initial safe runs ok
  have audit := full derive d plans s w bs z os xs seen codec initial safe runs ok
  have credentials := audit.payment.history.credentials
  have clean := CredentialBinding.accept_iff.mpr ⟨credentials.protectedCredentials,credentials.bound⟩
  obtain ⟨plan,inside⟩ := List.exists_mem_of_ne_nil plans credentials.portfolio.nonempty
  have protectedKeys := (credentials.portfolio.each plan inside).protectedKeys
  refine ⟨audit,EdHistory.report protectedKeys clean,fun _ _ _ => at_event audit.payment,?_⟩
  intro a listed c pos
  obtain ⟨pre,e,post,pk⟩ := (audit.audits a listed).peak c pos
  exact ⟨pre,e,post,pk,at_event audit.payment pk.1.miss.cut pk.2.1⟩

end SoraSwap.NativeEdPayment

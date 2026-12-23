/- SPDX-License-Identifier: Apache-2.0 -/
import NativeInlineRelease
import SoraSwap.CurlCredentials
import SoraSwap.InlineAccount
import SoraSwap.SignerSpelling

/-!
An offline audit for a single protected curl configuration. Combine the
actual capture and sent authorization checks with the payment verdict.
The client itself cannot infer the signer history or the handler trace.
-/
namespace SoraSwap.NativeCurlPayment

open PrivateHistory (Observation event)
open InlineAccount (check selected)
open NativePrivateHistory (Linked output)
open NativeInlineRelease (extra)
open NativePrivatePayment (Charged)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open NativeWallet (paid)
open NativePhysicalTrace (relevant)
open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open CurlRelease.Projection (files codecs)
open CurlBinding.Projection (read descriptor)
open ResponseTokens (Codecs Auth)
open SigningFiles (Bytes)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

structure Request where
  enc : Codecs
  credentials : ClientEcho.Credentials
  sent : Auth
  capture : CurlRelease.Capture
  curlOK : Bool
  fanoutOK : Bool
  idle : List Nat
  text : List String

def inspection (a : Request) : NativePrivateRelease.Inspection :=
  ⟨codecs a.enc,a.credentials,a.idle,a.text,files a.capture⟩

def delivered (a : Request) :=
  CurlRelease.Projection.release a.enc a.credentials
    (read a.credentials.login (some (descriptor a.sent))) a.capture a.curlOK a.fanoutOK

def release (table : List Rule) (fs : List AssetBinding.Function) (derive : Derive)
    {p : Population} {n : Nat} (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (xs : List (Observation p)) (a : Request) :=
  if check derive a.credentials xs && extra p (inspection a) then do
    let bytes ← delivered a
    let os ← output table fs derive d plans s w bs xs
    pure (os,bytes)
  else none

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Request} {out : List Bytes}
  {pre post : List LedgerEvent} {e : LedgerEvent}

theorem success :
    release table fs derive d plans s w bs xs a = some (os,out) ↔
      check derive a.credentials xs = true ∧ extra p (inspection a) = true ∧
      delivered a = some out ∧ output table fs derive d plans s w bs xs = some os := by
  unfold release
  split
  · rename_i ok
    rw [Bool.and_eq_true] at ok
    simp only [ok.1,ok.2,true_and,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def]
    constructor
    · rintro ⟨bytes,first,rs,second,eq⟩
      cases eq
      exact ⟨first,second⟩
    · exact fun h => ⟨out,h.1,os,h.2,rfl⟩
  · rename_i no
    rw [Bool.and_eq_true] at no
    simp [← and_assoc,no]

theorem distinct {i j : Nat} (one : Uses (xs.map event) i) (two : Uses (xs.map event) j)
    (different : p.secret i ≠ p.secret j) :
    release table fs derive d plans s w bs xs a = none := by
  rw [release,InlineAccount.distinct one two different,Bool.false_and]
  rfl

theorem missing_file {i : Nat} {delivery : BrowserSubmission.Delivery (p.context i)}
    {m : PrivateSelection.Material}
    (hit : Observation.browser i delivery m ∈ xs) (file : m.file ≠ none) :
    release table fs derive d plans s w bs xs a = none := by
  have bad : check derive a.credentials xs = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    rw [check,Bool.and_eq_true,List.all_eq_true] at ok
    have required := ok.2 _ hit
    simp [InlineAccount.matchesKey,file] at required
  rw [release,bad,Bool.false_and]
  rfl

theorem withheld (fail : delivered a = none) :
    release table fs derive d plans s w bs xs a = none := by
  simp [release,fail]

/-- A split spelling blocks the joint release, including the payment
    records. Success itself would supply the history and enrollment checks. -/
theorem adjacent {i : Nat} {left right : List CurlRelease.File} {f g : CurlRelease.File}
    {first last : Bytes} (use : Uses (xs.map event) i ∨ i ∈ a.idle)
    (order : files a.capture = left ++ f :: g :: right)
    (form : SignerSpelling.Spelling (p.secret i) (first ++ last))
    (suffix : List.IsSuffix first f.2) (start : List.IsPrefix last g.2) :
    release table fs derive d plans s w bs xs a = none := by
  cases h : release table fs derive d plans s w bs xs a with
  | none => rfl
  | some result =>
    obtain ⟨os,out⟩ := result
    obtain ⟨checked,enrolled,sent,history⟩ := success.mp h
    have blocked : delivered a = none :=
      SignerSpelling.adjacent (NativeInlineRelease.accepted history) checked
        (c := a.enc) (text := a.text) enrolled use order form suffix start
    rw [blocked] at sent
    contradiction

/-- Every retained principal event uses the same selected key. Each
    outgoing protected balance is charged against its own wallet plan. -/
def Origin (derive : Derive) (a : Request) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (bs : List (Block p n)) (xs : List (Observation p))
    (pre : List LedgerEvent) (e : LedgerEvent) (out : List Bytes) :=
  ∃ l x r first op last k req i j delivery material,
    steps bs = l ++ .invoke x :: r ∧ x.inv.ops = first ++ op :: last ∧ d.layout.event op = e ∧
    pre.filter relevant = NativeScale.events d.layout (AssetHistory.journal s (MultiSigner.invocations l)) ++
      first.map d.layout.event ∧
    x.tag = some (k,req) ∧ p.secret k = p.secret j ∧
    PrivateAuthority.Checked derive xs i j delivery req d.chain material ∧
    PrivateReplay.FromRead s (steps bs) l.length i ∧
    (∀ other, PrivateReplay.FromRead s (steps bs) other i → other = l.length) ∧
    selected derive a.credentials = some (p.secret j) ∧
    SignerSpelling.Outputs (p.secret k) a.capture out ∧
    ∀ payer, 0 < paid payer e → d.protect payer.account = true →
      payer.account = NativeOwnerRules.owner d.encoding (derive (p.secret j)) ∧
      Charged d plans bs pre e payer

theorem origin (safe : ∀ i, Uses (xs.map event) i → SignerSpelling.Outputs (p.secret i) a.capture out)
    (ok : check derive a.credentials xs = true)
    (r : NativePrivatePayment.Report entries table fs derive d plans s w bs z os xs)
    (cut : events os = pre ++ e :: post) (live : relevant e = true) :
    Origin derive a d plans s bs xs pre e out := by
  obtain ⟨l,x,u,first,op,last,t,k,req,j,delivery,sig,prior,b,later,approval,
    _,_,loc,leg,_,atEvent,beforeLeg,_,tag,_,_,_,_,_,_,_,_,_,_,_,_,_,_,via,owner⟩ :=
    r.every pre e post cut live
  obtain ⟨before,after,m,_,_,_,authority,alias,_,pos,unique,charge⟩ := via
  have hit : Observation.browser j delivery m ∈ xs := by
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp authority.position
    rw [← eq]
    exact List.getElem_mem _
  have used : Uses (xs.map event) j := .inl ⟨_,List.mem_map.mpr ⟨_,hit,rfl⟩⟩
  exact ⟨l,x,u,first,op,last,k,req,_,j,delivery,m,loc,leg,atEvent,beforeLeg,tag,alias,authority,
    pos,unique,InlineAccount.used ok used,by rw [alias]; exact safe j used,
    fun payer pos guard => ⟨owner payer pos guard,(charge payer pos guard).2⟩⟩

theorem positive {payer : Iroha.AssetKey} (pos : 0 < paid payer e) : relevant e = true := by
  cases e <;> simp [paid,relevant] at *
  all_goals split at pos <;> simp_all

theorem common {pre' post' : List LedgerEvent} {e' : LedgerEvent}
    {u v : Iroha.AssetKey}
    (each : ∀ left op right, events os = left ++ op :: right → relevant op = true →
      Origin derive a d plans s bs xs left op out)
    (first : events os = pre ++ e :: post) (pos : 0 < paid u e)
    (guard : d.protect u.account = true)
    (second : events os = pre' ++ e' :: post') (pos' : 0 < paid v e')
    (guard' : d.protect v.account = true) : u.account = v.account := by
  obtain ⟨_,_,_,_,_,_,_,_,_,i,_,_,_,_,_,_,_,_,_,_,_,one,_,charge⟩ := each _ _ _ first (positive pos)
  obtain ⟨_,_,_,_,_,_,_,_,_,j,_,_,_,_,_,_,_,_,_,_,_,two,_,charge'⟩ := each _ _ _ second (positive pos')
  rw [(charge u pos guard).1,(charge' v pos' guard').1,Option.some.inj (one.symm.trans two)]

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (out : List Bytes) : Prop where
  paidHistory : NativeInlineRelease.Report entries table fs derive d plans s w bs z os xs (inspection a)
  privateOutput : InlineCurl.Protected a.enc a.credentials a.sent
    (MultiSigner.events (steps bs)) a.idle a.text a.capture out
  protectedKeys : ∀ i, Uses (MultiSigner.events (steps bs)) i ∨ i ∈ a.idle →
    SignerSpelling.Outputs (p.secret i) a.capture out
  noFiles : a.credentials.files = []
  key : ∀ i, Uses (MultiSigner.events (steps bs)) i →
    selected derive a.credentials = some (p.secret i)
  every : ∀ pre e post, events os = pre ++ e :: post → relevant e = true →
    Origin derive a d plans s bs xs pre e out
  sameAccount : ∀ l op r u l' op' r' v,
    events os = l ++ op :: r → 0 < paid u op → d.protect u.account = true →
    events os = l' ++ op' :: r' → 0 < paid v op' → d.protect v.account = true →
    u.account = v.account

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (out : List Bytes), Linked derive bs xs →
    CurlBinding.Valid a.sent → CurlBinding.Valid a.credentials.login →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    release table fs derive d plans s w bs xs a = some (os,out) →
    Report entries table fs derive d plans s w bs z os xs a out

theorem verified (full : NativeInlineRelease.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs a out linked valid scanValid codec initial safe runs ok
  obtain ⟨checked,extraOK,data,history⟩ := success.mp ok
  have stable := ((PrivateHistory.passed_iff linked.native).mp (NativeInlineRelease.accepted history)).1
  obtain ⟨empty,provided⟩ := (InlineAccount.check_iff stable).mp checked
  have curl : CurlRelease.Projection.release a.enc a.credentials
      (read a.credentials.login (some (descriptor a.sent))) a.capture a.curlOK a.fanoutOK =
        some out := data
  have result := full derive d plans s w bs z os xs (inspection a) linked provided codec initial
    safe runs history extraOK (CurlRelease.released_iff.mp curl).2.1
  have protectedOut := InlineCurl.released valid scanValid result.payment.coverage curl
  have guarded : ∀ i, Uses (xs.map event) i → SignerSpelling.Outputs (p.secret i) a.capture out := by
    intro i used
    rw [linked.order] at used
    exact SignerSpelling.released protectedOut (.inl used)
  have each := fun pre e post cut live =>
    origin (a := a) guarded checked result.payment.payments (pre := pre) (e := e) (post := post) cut live
  refine ⟨result,protectedOut,fun _ => SignerSpelling.released protectedOut,empty,?_,each,?_⟩
  · intro i use
    exact InlineAccount.used checked (by rw [linked.order]; exact use)
  · intro l op r u l' op' r' v one pos guard two pos' guard'
    exact common each one pos guard two pos' guard'

open CurlCredentials.Projection (Parsed Basic validate)

/-- The two decoded Basic tables discharge both validity premises of
    the joint audit. The second read can be a different snapshot. -/
theorem validated {config scan : Parsed} {source second : Basic}
    (full : Checked entries table fs) (linked : Linked derive bs xs)
    (original : validate config.scheme source = some a.sent)
    (later : validate scan.scheme second = some a.credentials.login)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (safe : LedgerScale.Safe d.layout.scale s) (runs : Runs d s w bs z)
    (ok : release table fs derive d plans s w bs xs a = some (os,out)) :
    Report entries table fs derive d plans s w bs z os xs a out ∧
    CurlCredentials.Bound config scan a.sent a.credentials.login a.enc a.capture out :=
  ⟨full derive d plans s w bs z os xs a out linked (CurlCredentials.valid original)
      (CurlCredentials.valid later) codec initial safe runs ok,
    CurlCredentials.bound (k := a.credentials) (curlOK := a.curlOK) (fanoutOK := a.fanoutOK)
      original later (success.mp ok).2.2.1⟩

end SoraSwap.NativeCurlPayment

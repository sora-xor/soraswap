/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCurlDelivery
import SoraSwap.CurlDispatch

/-!
Run the final delivery checks independently of the offline payment audit.
An output refusal or short write leaves the authenticated payment history
intact. For any observed write, also protect the concatenation across each
requested path and across the entire delivery in chronological order.
-/
namespace SoraSwap.NativeCurlDispatch
open NativeCurlDelivery (Writer requested delivery scan trace jobs Excluded Paid)
open NativeCurlEvidence (Evidence)
open NativeCurlPayment (Request)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePrivateHistory (Linked)
open NativePortfolioProof (events)
open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation event)
open SigningFiles (Bytes)
open AssetAccess (Entry)
open AssetPath (Rule)
open CurlDelivery (Observed deliver)
open CurlDispatch (dispatch views)
open CurlJoined (joined)

def decision (a : Request) (e : Evidence) :=
  dispatch (requested e) a.enc a.credentials
    (CurlBinding.Projection.read a.credentials.login e.scanPipe) a.capture a.curlOK a.fanoutOK

def run (a : Request) (e : Evidence) (writer : Writer) :=
  deliver (delivery e writer) (decision a e)

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Request} {out : List Bytes} {e : Evidence}
  {writer : Writer} {item : CurlDelivery.Entry} {view : Bytes}

theorem delivered (ok : decision a e = some out) (writer : Writer) :
    scan a e = some out ∧ run a e writer = trace a e writer := by
  have same : scan a e = some out := (CurlDispatch.accepted.mp ok).1
  exact ⟨same,by rw [run,trace,same,ok]⟩

theorem refused (no : decision a e = none) (writer : Writer) :
    run a e writer = (false,[]) := by
  rw [run,no]
  rfl

theorem protects_prefix (linked : Linked derive bs xs)
    (report : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out)
    (ok : NativeCurlEvidence.release table fs derive d plans s w bs xs a e = some (os,out))
    (seen : CurlDispatch.Viewed (requested e) (run a e writer).2 view) :
    Excluded bs a e view ∧ Paid derive d plans bs os a e view := by
  obtain ⟨_,payment⟩ := NativeCurlEvidence.success.mp ok
  obtain ⟨account,extra,_,history⟩ := NativeCurlPayment.success.mp payment
  obtain ⟨tokens,keys,text⟩ := CurlDispatch.checked_prefix (d := delivery e writer)
    (NativeInlineRelease.accepted history) account extra seen
  refine ⟨⟨?_,tokens,text,?_⟩,?_⟩
  · have valid := CurlCredentials.valid (NativeCurlEvidence.admit_iff.mp report.admitted).2.1
    rw [report.credential.1] at valid
    exact tokens _ ⟨valid.2.1,_,.password report.credential.2,.inl rfl⟩
  · rw [linked.order] at keys
    exact keys
  · intro pre op post payer atEvent pos guarded
    obtain ⟨_,_,_,_,_,_,_,_,_,j,delivery,material,_,_,_,_,_,_,authority,_,_,selected,_,charge⟩ :=
      report.payment.every pre op post atEvent (NativeCurlPayment.positive pos)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sameKey,_⟩ := NativeCurlEvidence.admit_iff.mp report.admitted
    obtain ⟨owner,limit⟩ := charge payer pos guarded
    have member : Observation.browser j delivery material ∈ xs := by
      obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp authority.position
      rw [← eq]
      exact List.getElem_mem _
    have used : Uses (xs.map event) j := .inl ⟨_,List.mem_map.mpr ⟨_,member,rfl⟩⟩
    exact ⟨j,sameKey.trans selected,selected,owner,limit,(keys j (.inl used)).2⟩

theorem protects (linked : Linked derive bs xs)
    (report : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out)
    (ok : NativeCurlEvidence.release table fs derive d plans s w bs xs a e = some (os,out))
    {keep : CurlDelivery.Target → Bool} (group : keep ∈ views (requested e))
    (hit : item ∈ (run a e writer).2)
    (seen : Observed (joined keep (run a e writer).2) view) :
    Excluded bs a e view ∧ Paid derive d plans bs os a e view := by
  exact protects_prefix linked report ok (CurlDispatch.joined_view group hit seen)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (e : Evidence) (out : List Bytes)
    (writer : Writer) : Prop where
  audit : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out
  result : (decision a e = none ∧ run a e writer = (false,[])) ∨
    (decision a e = some out ∧ run a e writer = trace a e writer ∧
      NativeCurlDelivery.Report entries table fs derive d plans s w bs z os xs a e out writer)
  partials : ∀ view, CurlDispatch.Viewed (requested e) (run a e writer).2 view →
    Excluded bs a e view ∧ Paid derive d plans bs os a e view
  every : ∀ keep ∈ views (requested e), ∀ item ∈ (run a e writer).2, ∀ view,
    Observed (joined keep (run a e writer).2) view →
      Excluded bs a e view ∧ Paid derive d plans bs os a e view

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (e : Evidence) (out : List Bytes) (writer : Writer),
    Linked derive bs xs → (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z → NativeCurlEvidence.release table fs derive d plans s w bs xs a e = some (os,out) →
    Report entries table fs derive d plans s w bs z os xs a e out writer

theorem verified (full : NativeCurlDelivery.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs a e out writer linked codec initial safe runs ok
  have base := full derive d plans s w bs z os xs a e out writer linked codec initial safe runs ok
  refine ⟨base.audit,?_,fun _ seen => protects_prefix linked base.audit ok seen,
    fun _ group _ hit _ seen => protects linked base.audit ok group hit seen⟩
  cases result : decision a e with
  | none => exact .inl ⟨rfl,refused result writer⟩
  | some ys =>
    obtain ⟨same,yes⟩ := delivered result writer
    have eq := Option.some.inj (same.symm.trans base.decision)
    cases eq
    exact .inr ⟨rfl,yes,base⟩

open NativeCurlEvidence (exchange witness)
open NativeCurlDelivery (fixtureWriter short)
open NativeCredentialExample (fixture)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open SignedFunding (start root)
open NativeInlineExample (log)
open NativePolicyExample (opening)
open NativeFunding (transfer payer)
open NativeCurlExample (bytes)
open NativePrivatePayment (Charged)
open PermitFunding (people)

theorem allowed : decision exchange witness = some bytes := by
  decide +kernel

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ source ∈ entries, source.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund source k v h z]
    events [out] = [transfer] ∧
    NativeCurlEvidence.release table fs fixture d [main,idle] start opening bs log exchange witness =
      some ([out],bytes) ∧
    decision exchange witness = some bytes ∧
    (run exchange witness (fixtureWriter 1)).1 = true ∧
    run exchange witness (fixtureWriter 0) = (false,[short]) ∧
    joined CurlDispatch.every (run exchange witness (fixtureWriter 0)).2 = [111] ∧
    Excluded bs exchange witness [111] ∧
    Charged d [main,idle] bs [] transfer payer ∧
    ∃ i, InlineAccount.selected fixture exchange.credentials = some (people.secret i) ∧
      payer.account = NativeOwnerRules.owner d.encoding (fixture (people.secret i)) ∧
      ∀ word, SignerSpelling.Spelling (people.secret i) word → ¬ List.IsInfix word [111]

theorem example_ok (prior : NativeCurlDelivery.Example entries table fs) :
    Example entries table fs := by
  obtain ⟨source,mem,name,out,each⟩ := prior
  refine ⟨source,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨movement,ok,_,yes,no,privacy,charged,origin⟩ := test v' h' pad
  have truncated := (delivered allowed (fixtureWriter 0)).2.trans no
  exact ⟨movement,ok,allowed,by rw [(delivered allowed _).2,yes],truncated,
    by rw [truncated]; rfl,privacy,charged,origin⟩

end SoraSwap.NativeCurlDispatch

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFundingReport
import NativeFundingView
import NativeCurlPayment

/-!
A local observation of the combined curl and payment audit for a single
enrolled wallet. Keep only the funding pair. No record, account, signer,
response bytes or failure diagnostic is a field of the observation.
-/
namespace SoraSwap.NativeFundingPrivacy
open FundingPlan (Flow empty total close Prefixes)
open NativeFundingView (answer)
open NativeSeries (Settings Block Runs)
open NativePortfolio (Plan key)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativeCurlPayment (Request release)
open NativePrivateHistory (Linked)
open NativeFundingPeak (quantity flow summary)
open NativeWallet (paid volume)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open SigningFiles (Bytes)
open CredentialBinding (Derive)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n m : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Request} {out : List Bytes}
  {i : Nat} {b : Plan n} {x : Flow}

def cell (b : Plan n) : FundingLedger.Cell n := .balance b.wallet.asset b.wallet.account

abbrev Result := Option (List Record × List Bytes)

def view (d : Settings n) (plans : List (Plan n)) (i : Nat) (result : Result) : Option Flow := do
  let b ← plans[i]?
  let pair ← result
  pure (summary d.layout pair.1 (cell b))

theorem present {result : Result} :
    view d plans i result = some x ↔
    ∃ b os out, plans[i]? = some b ∧ result = some (os,out) ∧
      summary d.layout os (cell b) = x := by
  cases h : plans[i]? with
  | none => simp [view,h]
  | some b =>
    cases result with
    | none => simp [view,h]
    | some pair => rcases pair with ⟨os,out⟩; simp [view,h]

theorem withheld {result : Result} :
    view d plans i result = none ↔ plans[i]? = none ∨ result = none := by
  cases h : plans[i]? <;> cases result <;> simp [view,h]

/-- Identity, order and length of unrelated events have no bearing on this view. -/
def movements (d : Settings n) (b : Plan n) (os : List Record) :=
  ((events os).map (flow d.layout (cell b))).filter (fun f => decide (f ≠ empty))

theorem erase {α : Type} (f : α → Flow) (l : List α) :
    total id ((l.map f).filter fun y => decide (y ≠ empty)) = total f l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.filter_cons]
    split
    · rw [total,ih,total,id]
    · rename_i h
      have eq : f y = empty := by simpa using h
      rw [ih,total,eq]
      simp [FundingPlan.join,empty]

theorem same {d' : Settings m} {plans' : List (Plan m)} {j : Nat} {b' : Plan m}
    {rs : List Record} {bytes : List Bytes}
    (left : plans[i]? = some b) (right : plans'[j]? = some b')
    (eq : movements d b os = movements d' b' rs) :
    view d plans i (some (os,out)) = view d' plans' j (some (rs,bytes)) := by
  have e := congrArg (total id) eq
  rw [movements,movements,erase,erase] at e
  simp [view,left,right,summary,e]

theorem disclosure (d : Settings n) (plans : List (Plan n)) (i : Nat) (r : Result)
    (d' : Settings m) (plans' : List (Plan m)) (j : Nat) (r' : Result) :
    view d plans i r = view d' plans' j r' ↔
      ∀ q, answer (view d plans i r) q = answer (view d' plans' j r') q :=
  NativeFundingView.canonical

theorem queries (hit : plans[i]? = some b) (q r : Nat) :
    answer (view d plans i (some (os,out))) q = some r ↔
    Prefixes (flow d.layout (cell b)) q (events os) ∧
      r + volume (paid (key d b)) (events os) =
        q + volume (NativeWallet.received (key d b)) (events os) := by
  have ok : view d plans i (some (os,out)) = some (summary d.layout os (cell b)) :=
    present.mpr ⟨b,os,out,hit,rfl,rfl⟩
  rw [ok,NativeFundingView.answer_iff,summary,← FundingPlan.prefixes]
  refine and_congr_right fun h => ?_
  have eq := FundingPlan.equation h
  constructor
  · rintro rfl
    exact eq
  · intro closes
    exact Nat.add_right_cancel (eq.trans closes.symm)

structure Release (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (xs : List (Observation p)) (a : Request)
    (i : Nat) (x : Flow) (b : Plan n) (os : List Record) (out : List Bytes) : Prop where
  position : plans[i]? = some b
  output : release table fs derive d plans s w bs xs a = some (os,out)
  guarded : NativeCurlPayment.Report entries table fs derive d plans s w bs z os xs a out
  authorized : NativeFundingReport.Signed entries table fs derive d plans s w bs z os xs
  amount : summary d.layout os (cell b) = x
  opening : x.need ≤ quantity d.layout w.numeric.ledger (cell b)
  closing : answer (some x) (quantity d.layout w.numeric.ledger (cell b)) =
    some (quantity d.layout z.numeric.ledger (cell b))
  gross : x.need ≤ volume (paid (key d b)) (events os)
  capped : volume (paid (key d b)) (events os) ≤ b.maximum
  source : 0 < x.need →
    ∃ pre e post, NativeFundingPeak.Witness entries table fs (NativePortfolio.select d b)
      s w bs z os (cell b) pre e post ∧ 0 < paid (key d b) e ∧
      NativeCurlPayment.Origin derive a d plans s bs xs pre e out

def Admitted (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (xs : List (Observation p)) (a : Request) :=
  ∀ i x, view d plans i (release table fs derive d plans s w bs xs a) = some x →
    ∃ b os out, Release entries table fs derive d plans s w bs z xs a i x b os out

/-- A wallet limit suffices to characterize disclosure on a bounded range,
    even for a denied audit. No search is executed by the audit. -/
theorem bounded (ok : Admitted entries table fs derive d plans s w bs z xs a)
    (found : plans[i]? = some b) {reply : Nat → Option Nat} :
    let v := view d plans i (release table fs derive d plans s w bs xs a)
    (∀ q ≤ b.maximum, reply q = answer v q) → NativeFundingView.recover reply b.maximum = v := by
  intro v replies
  apply NativeFundingView.recover_of_bound _ replies
  intro x hit
  obtain ⟨other,os,out,cert⟩ := ok i x hit
  have eq := Option.some.inj (cert.position.symm.trans found)
  subst other
  exact Nat.le_trans cert.gross cert.capped

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store)
    (xs : List (Observation p)) (a : Request), Linked derive bs xs →
    CurlBinding.Valid a.sent → CurlBinding.Valid a.credentials.login →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z → Admitted entries table fs derive d plans s w bs z xs a

theorem verified (funding : NativeFundingReport.Private entries table fs)
    (screen : NativeCurlPayment.Checked entries table fs) : Checked entries table fs := by
  intro n p derive d plans s w bs z xs a linked auth login codec initial safe runs i x seen
  obtain ⟨b,os,out,hit,ok,rfl⟩ := present.mp seen
  have member := List.mem_of_getElem? hit
  have guarded := screen derive d plans s w bs z os xs a out linked auth login codec initial safe runs ok
  have signed := funding derive d plans s w bs z os xs linked codec initial safe runs
    (NativeCurlPayment.success.mp ok).2.2.2
  have facts := signed.audits b member
  have amounts := facts.every (cell b)
  have limits := (signed.payment.history.credentials.portfolio.each b member).payments
  refine ⟨b,os,out,hit,ok,guarded,signed,rfl,amounts.covered,
    NativeFundingView.answer_iff.mpr ⟨amounts.covered,amounts.final.symm⟩,
    NativeFundingView.bound (flow d.layout (cell b)) (events os),
    Nat.le_trans limits.2.1 limits.2.2.1,?_⟩
  intro pos
  obtain ⟨pre,e,post,peak⟩ := facts.peak (cell b) pos
  exact ⟨pre,e,post,peak,peak.1.positive,guarded.every pre e post peak.1.miss.cut peak.2.1⟩

end SoraSwap.NativeFundingPrivacy

/- SPDX-License-Identifier: Apache-2.0 -/
import NativePrivateHistory
import SoraSwap.PrivateAuthority
import SoraSwap.PrivateCount

/-!
Tie the first release of each authorized request to the material read at
that position. One read may cover multiple operations of one invocation.
A second successful invocation cannot use the same occurrence. All this
evidence is private and does not change the published records.
-/
namespace SoraSwap.NativePrivatePayment

open CredentialBinding (Derive)
open PrivateHistory (Observation event)
open PrivateReplay (FromRead)
open NativePrivateHistory (Linked output)
open NativePortfolio (Plan key)
open NativePortfolioProof (events reserve)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePhysicalTrace (relevant)
open NativeWallet (paid volume)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open MultiSigner (Step)
open Iroha (AssetKey LedgerEvent)

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {pre post : List LedgerEvent} {e : LedgerEvent}

/-- Gross payments include the outgoing leg of a self-transfer. -/
def Charged (d : Settings n) (plans : List (Plan n)) (bs : List (Block p n))
    (pre : List LedgerEvent) (e : LedgerEvent) (payer : AssetKey) : Prop :=
  ∃ plan ∈ plans, key d plan = payer ∧
    (∀ other ∈ plans, key d other = payer → other = plan) ∧
    volume (paid payer) pre + paid payer e ≤ reserve bs plan ∧
    reserve bs plan ≤ plan.maximum

theorem charge (report : NativePortfolioProof.Report entries table fs d plans s w bs z os)
    (cut : events os = pre ++ e :: post) (payer : AssetKey)
    (positive : 0 < paid payer e) (guarded : d.protect payer.account = true) :
    Charged d plans bs pre e payer := by
  have hit : e ∈ events os := by rw [cut]; simp
  have src : NativeDebitCover.source e = some payer := by
    cases e <;> simp [paid] at positive
    all_goals split at positive <;> simp_all only [Nat.lt_irrefl,NativeDebitCover.source]
  obtain ⟨a,mem,eq,only⟩ := report.unique e hit payer src guarded
  have bounds := (report.each a mem).payments
  refine ⟨a,mem,eq,only,?_,bounds.2.2.1⟩
  rw [← eq]
  exact (bounds.2.2.2.2 pre e post cut).1

def Via (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (bs : List (Block p n)) (xs : List (Observation p))
    (pre : List LedgerEvent) (e : LedgerEvent) (l r : List (Step p n))
    (k : Nat) (req : CanonicalRequest.Accepted) (j : Nat)
    (delivery : BrowserSubmission.Delivery (p.context j)) : Prop :=
  ∃ before after material,
    MultiSigner.events l = before ++ .send j (.browser delivery) :: after ∧
    (∀ i, SharedObserver.Before (MultiSigner.events l) i
      (.signature k (CanonicalRequest.signed (p.sha k) req.val)) ↔ before.length < i) ∧
    PrivatePosition.At derive xs before j delivery (after ++ MultiSigner.events r) ∧
    PrivateAuthority.Checked derive xs before.length j delivery req d.chain material ∧
    p.secret k = p.secret j ∧ p.verification k = material.publicKey ∧
    FromRead s (steps bs) l.length before.length ∧
    (∀ other, FromRead s (steps bs) other before.length → other = l.length) ∧
    ∀ payer, 0 < paid payer e → d.protect payer.account = true →
      payer.account = d.encoding.name (AccountHeader.identifier material.publicKey.val) ∧
      Charged d plans bs pre e payer

theorem attributed (seen : Linked derive bs xs)
    (report : NativePrivateHistory.Report entries table fs derive d plans s w bs z os xs)
    (cut : events os = pre ++ e :: post) (positive : relevant e = true) :
    NativeCredentials.Authorized derive d s bs pre e post (Via derive d plans s bs xs pre e) := by
  obtain ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,_,owner⟩ :=
    report.credentials.every pre e post cut positive
  refine ⟨l,x,r,first,op,last,t,k,req,j,delivery,sig,prior,b,later,a,blocks,interval,
    loc,leg,ran,atEvent,before,after,tag,early,listed,issued,uses,root,bound,wire,
    address,method,account,payload,confirm,pk,header,?_,owner⟩
  obtain ⟨left,right,split,threshold⟩ := early.2
  have pos : MultiSigner.events (steps bs) =
      left ++ .send j (.browser delivery) :: (right ++ MultiSigner.events r) := by
    rw [loc,show MultiSigner.events (l ++ .invoke x :: r) = MultiSigner.events l ++
      MultiSigner.events r by simp [MultiSigner.events],split,List.append_assoc,List.cons_append]
  have found := PrivatePosition.located seen.native report.same (seen.order.trans pos)
  obtain ⟨m,checked⟩ := PrivateAuthority.observe found early.1.2.2.1 bound confirm header
  have active : x.inv.ops ≠ [] := by rw [leg]; simp
  have claim : FromRead s (steps bs) l.length left.length :=
    ⟨l,x,r,t,k,req,j,delivery,loc,rfl,ran,active,tag,early.1,by rw [pos]; simp⟩
  have portfolio := report.credentials.portfolio
  obtain ⟨plan,mem⟩ := List.exists_mem_of_ne_nil plans portfolio.nonempty
  have protectedKeys := (portfolio.each plan mem).protectedKeys
  refine ⟨left,right,m,split,threshold,found,checked,early.1.1,pk.trans checked.pair.symm,
    claim,fun _ other => PrivateReplay.unique protectedKeys other claim,?_⟩
  intro payer paidOut protectedAccount
  refine ⟨?_,charge portfolio cut payer paidOut protectedAccount⟩
  rw [checked.pair]
  exact owner payer paidOut protectedAccount

/-- Count actual browser observations available at this point, excluding
    later deliveries, other HTTP traffic and detached signatures. -/
def Capacity (s : Ledger.State n) (bs : List (Block p n)) (xs : List (Observation p)) :=
  ∀ l r, steps bs = l ++ r →
    (PostedHistory.posted s l).length ≤
      (((xs.take (MultiSigner.events l).length).map event).filter PrivateCount.browser).length

theorem capacity (seen : Linked derive bs xs) (safe : SharedSeries.Protected s (steps bs)) :
    Capacity s bs xs := by
  intro l r split
  have order : xs.map event = MultiSigner.events l ++ MultiSigner.events r := by
    rw [seen.order,split]; simp [MultiSigner.events]
  rw [List.map_take,order,List.take_left]
  exact PrivateCount.prefix_bound safe split

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) : Prop where
  history : NativePrivateHistory.Report entries table fs derive d plans s w bs z os xs
  every : ∀ pre e post, events os = pre ++ e :: post → relevant e = true →
    NativeCredentials.Authorized derive d s bs pre e post (Via derive d plans s bs xs pre e)
  counts : Capacity s bs xs
  single : ∀ i a b, FromRead s (steps bs) a i → FromRead s (steps bs) b i → a = b

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)), Linked derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    output table fs derive d plans s w bs xs = some os →
    Report entries table fs derive d plans s w bs z os xs

theorem verified (full : NativePrivateHistory.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs seen codec initial safe observed ok
  have report := full derive d plans s w bs z os xs seen codec initial safe observed ok
  obtain ⟨a,hit⟩ := List.exists_mem_of_ne_nil plans report.credentials.portfolio.nonempty
  have guard := (report.credentials.portfolio.each a hit).protectedKeys
  exact ⟨report,fun _ _ _ cut rel => attributed seen report cut rel,capacity seen guard,
    fun _ _ _ => PrivateReplay.unique guard⟩

theorem refused (full : Checked entries table fs) (seen : Linked derive bs xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (safe : LedgerScale.Safe d.layout.scale s) (observed : Runs d s w bs z)
    (missing : ¬ Capacity s bs xs) : output table fs derive d plans s w bs xs = none := by
  cases h : output table fs derive d plans s w bs xs with
  | none => rfl
  | some records =>
    exact (missing (full derive d plans s w bs z records xs seen codec initial safe observed h).counts).elim

end SoraSwap.NativePrivatePayment

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStatementTicket
import NativeWalletLine

/-!
A released debit uses the enrolled key for three different messages.
Recover the exact transaction and HTTP authorizations at the charged
occurrence and the independent statement authorization. Equality of
signature text across two messages would require a collision of reduced
challenges under that key. No collision-resistance axiom is introduced.
-/
namespace SoraSwap.NativeStatementDebit
open NativeStatementTicket (Base Ticket describe)
open StatementAuthority (Attempt Authorized)
open StatementMessage (encode)
open NativeSeries (Settings Block steps)
open NativePortfolio (Plan key)
open NativeProgram (Store)
open NativeCompact (Record)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open NativeWalletLine (Line)
open NativeWallet (paid)
open AssetAccess (Entry)
open AssetPath (Rule)
open MultiSigner (ledger)
open Iroha (LedgerEvent)
open EdPublic (derive)
open EdDelivery (Evidence)
open SignatureReuse (Collision)

variable {n : Nat} {p : Population} {table : List Rule} {fs : List AssetBinding.Function}
  {d : Settings n} {plans : List (Plan n)} {b : Plan n} {s : Ledger.State n}
  {w z : Store} {bs : List (Block p n)} {os : List Record} {xs : List (Observation p)}
  {i : Nat} {flow : FundingPlan.Flow} {pre post : List LedgerEvent} {e : LedgerEvent}
  {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n} {l r : Iroha.Ledger}
  {base : Base} {t : Ticket} {attempt : Attempt}

structure Signatures (base : Base) (t : Ticket) (attempt : Attempt)
    (p : Population) (j : Nat) (delivery : BrowserSubmission.Delivery (p.context j))
    (sig : String) : Prop where
  enrolled : derive (p.secret j) = t.target.publicKey
  reader : Authorized (describe base t) attempt
  submission : BrowserSubmission.Bound delivery sig
  verified : RequestDigests.Verified delivery.sent sig
  inner : Evidence t.target.publicKey (PayloadHash.signing delivery.sent.exchange.draft.payload) sig
  outer : Evidence t.target.publicKey (CanonicalRequest.signed BodyHash.digest delivery.sent.req)
    delivery.sent.wire.headers.signature
  different :
    let read := encode (describe base t)
    let tx := PayloadHash.signing delivery.sent.exchange.draft.payload
    let http := CanonicalRequest.signed BodyHash.digest delivery.sent.req
    read ≠ tx ∧ read ≠ http ∧ tx ≠ http
  reuse :
    let read := encode (describe base t)
    let tx := PayloadHash.signing delivery.sent.exchange.draft.payload
    let http := CanonicalRequest.signed BodyHash.digest delivery.sent.req
    let text := attempt.request.signature
    (sig = text → Collision t.target.publicKey read tx text) ∧
    (delivery.sent.wire.headers.signature = text → Collision t.target.publicKey read http text) ∧
    (delivery.sent.wire.headers.signature = sig → Collision t.target.publicKey tx http sig)

theorem signatures {j : Nat} {delivery : BrowserSubmission.Delivery (p.context j)} {sig : String}
    (owner : derive (p.secret j) = t.target.publicKey)
    (reader : Authorized (describe base t) attempt) (browser : BrowserSubmission.Bound delivery sig)
    (checked : RequestDigests.Verified delivery.sent sig) :
    Signatures base t attempt p j delivery sig := by
  have tx := SignatureReuse.evidence checked.transaction
  have http := SignatureReuse.evidence checked.request
  change Evidence (derive (p.secret j)) _ _ at tx http
  rw [owner] at tx http
  have binding := EdPublic.conforms.mpr owner
  refine ⟨owner,reader,browser,checked,tx,http,⟨StatementMessage.not_transaction _ _,
    StatementMessage.not_request _ _ _,checked.separate⟩,?_,?_,?_⟩
  · intro same
    rw [same] at tx
    exact StatementAuthority.transaction reader binding _ tx
  · intro same
    rw [same] at http
    exact StatementAuthority.http reader binding _ _ http
  · intro same
    rw [same] at http
    exact (SignatureReuse.explain binding tx http).resolve_left checked.separate

def Charged (base : Base) (t : Ticket) (attempt : Attempt) (d : Settings n)
    (plans : List (Plan n)) (b : Plan n) (s : Ledger.State n) (bs : List (Block p n))
    (xs : List (Observation p)) (pre : List LedgerEvent) (e : LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) :=
  ∃ left call right first last finish k req j delivery sig,
    steps bs = left ++ .invoke call :: right ∧ call.inv.entry = root ∧
    call.inv.ops = first ++ op :: last ∧
    (PostedLeg.log s left).length + first.length = (pre.filter NativePhysicalTrace.relevant).length ∧
    OperationDelta.At call.inv.auth (ledger s left) first op last finish u v ∧
    call.tag = some (k,req) ∧ SharedSafety.Earliest left k req j delivery ∧
    NativeRequest.Read d plans s bs xs pre e left right k req j delivery ∧
    Signatures base t attempt p j delivery sig ∧ p.verification k = t.target.publicKey ∧
    0 < paid t.target.balance e ∧
    paid t.target.balance e ≤ SharedBudget.gross b.wallet.asset b.wallet.account call.inv.ops ∧
    SharedBudget.gross b.wallet.asset b.wallet.account call.inv.ops ≤ b.wallet.amount req.val

theorem charged (identity : key d b = t.target.balance ∧ b.wallet.key = t.target.publicKey)
    (reader : Authorized (describe base t) attempt)
    (line : Line table fs d plans b s w bs z os xs i flow pre e post root op u v l r)
    (debit : 0 < flow.need) : Charged base t attempt d plans b s bs xs pre e root op u v := by
  obtain ⟨left,call,right,first,last,finish,k,req,j,delivery,sig,loc,entry,ops,rank,delta,
    tag,early,source,browser,checks,_,pk,derived,_,_,_,positive,cost,budget⟩ := line.debit debit
  rw [identity.1] at positive cost
  exact ⟨left,call,right,first,last,finish,k,req,j,delivery,sig,loc,entry,ops,rank,delta,
    tag,early,source,signatures (derived.trans identity.2) reader browser checks,
    pk.trans identity.2,positive,cost,budget⟩

end SoraSwap.NativeStatementDebit

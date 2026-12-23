/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Output
import NativeC10UserSet

/-!
Bind a verified image archive to a browser, its deployed payment receipt
and the corresponding signer and output projections. The local verdict
is computed within the credential boundary and has to be trusted by any
remote consumer. No secret inputs are required by the public checks.
-/
namespace SoraSwap.NativeC10Package
open NativeC10Controller (History)
open NativeC10Consent (Users Limits guarded)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site Reached)
open NativeC10Single (count)
open Iroha (AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeC10Gate (project)
open NativeC10Verification (publicInput)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals)
open CodeC10HostFrame (Word)

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

variable {n : Nat} {codes : List Nat} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {tables : List CodeC10Selectors.Table} {messages : List Bytes}
open NativeC10Payment (Receipt Accounted configured)
open NativeC10Batch (Piece)
open NativeC10Settlement (tagged)
open NativeC10User (Attested packets localCheck)
open MultiSigner (events)
open PostedHistory (batch)
open CodeC10Events (observed)

variable {catalog : List CodeC10Selectors.Row}

def verify (files : List Loaded) (codes : List Nat) (table : CodeC10Dispatch.Table)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (captures : List (List Site))
    (r : Run n Word) (xs : List (Input n)) (tr : View n) :=
  localCheck (events r.xs) &&
  NativeC10User.verify (packets enc i.caller (events r.xs)) &&
  NativeC10Payment.verify files codes table ctx hist states i enc m protect limit strict d w
    r.d.network query fees s names lit (count r.xs) captures (publicInput r xs) (project enc chain r) tr

structure Record (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation)
    (enc : Encoding) (chain : UInt16) (m : Layout n) (protect : Users)
    (limit : Limits) (strict : Bool) (d : Domains) (w v : Store)
    (r : Run n Word) (xs : List (Input n)) (tr : View n) (captures : List (List Site))
    (names : CodePublicFrame.Names n) (lit : Literals) (cs : List Call)
    (rs : List Row) (log : List LedgerEvent) (call : MultiSigner.Call n)
    (a : AssetPermit.Approval n) (req : Accepted) : Prop where
  checked : Checked files bundle names lit r
  receipt : Receipt files codes bundle table (configured files codes ctx enc hist) hist states
    i enc chain m protect limit strict d w v r xs tr captures cs rs log call a req
  signatures : Attested i enc r call a req
  piece : Piece chain r.p enc m protect r.s w v r.xs (tagged rs) (batch call)
  predicted : NativeC10Output.predict names lit (publicInput r xs) = r.calls.map observed
  debits : ∀ k : AssetKey, guarded protect i.caller k.account = true →
    ∀ pre e post u, log = pre ++ e :: post → Iroha.replay pre w.numeric.ledger = .ok u →
      0 < Native.debit u k e →
      Accounted files codes messages (configured files codes ctx enc hist) hist states i enc chain
        m strict d w r tr cs rs call a req k pre u e

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {captures : List (List Site)}
    {r : Run n Word} {xs : List (Input n)} {tr : View n},
    i.catalog = catalog → Checked files bundle names lit r → xs.map Input.event = r.calls →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    (∀ hs ∈ captures, ∀ h ∈ hs, Reached files h) →
    verify files codes table ctx hist states i enc chain m protect limit strict d w query fees s
      names lit captures r xs tr = true →
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr captures names lit cs rs log call a req

theorem sound (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages)
    (selectors : CodeC10Selectors.Verified files bundle catalog) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit captures
    r xs tr exactCatalog h order ready valid start prior aligned seen pass
  simp only [verify,Bool.and_eq_true] at pass
  obtain ⟨⟨auth,sigs⟩,payment⟩ := pass
  subst catalog
  obtain ⟨v,cs,rs,log,call,a,req,receipt⟩ := NativeC10Payment.accepted ok archive selectors h
    order ready valid start prior aligned seen payment
  exact ⟨v,cs,rs,log,call,a,req,h,receipt,NativeC10User.attested receipt h auth sigs,
    NativeC10Batch.piece receipt h auth sigs,NativeC10Output.complete ok h,
    fun _ guard _ _ _ _ cut before charged => receipt.atDebit ok archive h guard cut before charged⟩

end SoraSwap.NativeC10Package

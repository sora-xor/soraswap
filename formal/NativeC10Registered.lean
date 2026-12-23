/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Backed

/-!
One public decision checks registration, lifecycle eligibility, per-step
binding and grants, the signed principal journal and native settlement.
-/
namespace SoraSwap.NativeC10Registered
open NativeC10Registry (Context Capture observe)
open NativeC10Admission (launch)
open NativeC10Backed (History)
open NativeC10Invocation (Joined)
open NativeC10Disclosure (reconstruct)
open NativeC10Selection (method)
open NativeC10Deployment (Certified)
open NativeC10Route (Site Reached)
open NativeC10Authority (path)
open NativeC10Single (Single count)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Audit (Prefixes)
open NativeC10Privacy (View)
open NativeC10Protection (Protected)
open NativeC10Authority (Invocation)
open NativeC10Live (Audited Observe)
open NativeC10Gate (project Evidence)
open NativeC10Verification (Public publicInput)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store Call)
open NativeDirect (Row segments)
open NativeEffects (trace)
open CodeC10HostQueue (Input State Pricing change stamp)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)
open MultiSigner (journal)


variable {n : Nat}

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

/-- The 32-byte identity used by both the signed HTTP request and
contract address derivation. The account display discriminant is separate. -/
def networkOK (ctx : Context) (network : Bytes) :=
  network.length == 32 && network == ctx.network

def Deployed (ctx : Context) (req : Accepted) (name : String) :=
  ∃ deployment, ctx.deployment name = some deployment ∧
    deployment.network = req.val.network ∧ NativeC10Address.derive deployment = name ∧
    NativeC10Address.dataspace name = some deployment.space.toNat

structure OnNetwork (ctx : Context) (i : Invocation) (tr : View n)
    (r : Run n Word) (req : Accepted) : Prop where
  signed : req.val.network = r.d.network
  registry : req.val.network = ctx.network
  root : Deployed ctx req i.root.address
  every : ∀ e ∈ tr.host.rows, ∀ pre x post, path i e.origin = some (pre ++ x :: post) →
    Deployed ctx req x.address

theorem OnNetwork.unique {ctx other : Context} {i : Invocation} {tr : View n}
    {r : Run n Word} {req : Accepted}
    (a : OnNetwork ctx i tr r req) (b : OnNetwork other i tr r req) :
    ctx.network = other.network :=
  a.registry.symm.trans b.registry

def verify (files : List CodeC10Policy.Loaded) (codes : List Nat) (table : CodeC10Dispatch.Table)
    (ctx : Context) (states : Capture) (i : Invocation) (enc : Encoding) (m : Layout n)
    (protect : AccountId → Bool) (limit : AssetKey → Nat) (d : Domains) (w : Store) (network : Bytes)
    (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals)
    (attempts : Nat) (captures : List (List Site)) (p : Public n) (data : Evidence) (tr : View n) :=
  networkOK ctx network && (tr.host.rows.all fun e => launch files codes ctx enc i (states 0 w) e.origin) &&
    NativeC10Invocation.verify files table i (observe files codes ctx enc states)
      m protect limit d w query fees s names lit attempts captures p data tr

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w v : Store} {tr : View n} {limit : AssetKey → Nat}
  {protect : AccountId → Bool} {cs : List Call} {rs : List Row} {log : List LedgerEvent}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r u : Run n Word} {xs ys : List (Input n)}
  {s : State n} {fees : Pricing n} {query : Option Catalog}
  {captures : List (List Site)}

theorem wrongNetwork {network : Bytes} (mismatch : network ≠ ctx.network)
    (attempts : Nat) (p : Public n) (data : Evidence) :
    verify files codes table ctx states i enc m protect limit d w network query fees s names lit
      attempts captures p data tr = false := by
  simp [verify,networkOK,mismatch]

theorem network {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : Accepted}
    (ok : CodeC10Coverage.Verified files bundle table)
    (hashes : CodeC10Registry.Verified files codes)
    (cert : Certified files bundle i (observe files codes ctx enc states)
      m protect limit d w v enc chain r xs tr cs rs log)
    (one : Single i (observe files codes ctx enc states) enc chain m d w r call a req)
    (checked : networkOK ctx r.d.network = true) : OnNetwork ctx i tr r req := by
  obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp one.approved
  have signed : req.val.network = r.d.network := by rw [← one.request]; exact issued.valid.net
  simp only [networkOK,Bool.and_eq_true,beq_iff_eq] at checked
  have agreement := signed.trans checked.2
  have bound : ∀ {nested x actor}, NativeC10Identity.Live i.catalog
      (observe files codes ctx enc states 0 w) nested x actor → Deployed ctx req x.address := by
    intro nested x actor live
    obtain ⟨_,_,_,_,_,address,_⟩ := (NativeC10Registry.attested
      (ctx := ctx) (s := states 0 w) (enc := enc) ok hashes cert.selectors live).selected
    obtain ⟨dep,source,net,_,derived,space⟩ := address.source
    exact ⟨dep,source,net.trans agreement.symm,derived,by rw [space]; exact address.decoded⟩
  obtain ⟨_,_,root⟩ := NativeC10Authority.root_iff.mp cert.live.initial
  refine ⟨signed,agreement,bound root,?_⟩
  intro e mem pre x post found
  have queued := cert.live.queued e mem
  obtain ⟨_,live,_⟩ := queued.rechecked queued found
  exact bound live

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (hashes : CodeC10Registry.Verified files codes)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (seen : ∀ hs ∈ captures, ∀ h ∈ hs, Reached files h)
    (pass : verify files codes table ctx states i enc m protect limit d w r.d.network query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr = true) :
    ∃ v cs rs log call a req front rest,
      Certified files bundle i (observe files codes ctx enc states)
        m protect limit d w v enc chain r xs tr cs rs log ∧
      Single i (observe files codes ctx enc states) enc chain m d w r call a req ∧
      Joined files bundle table i (observe files codes ctx enc states) m d w enc chain r captures ∧
      History files codes ctx states i enc chain m d w r tr ∧
      OnNetwork ctx i tr r req ∧
      r.xs = front ++ .invoke call :: rest ∧
      WriterBody.Released r.d.users front a.ticket.key req (WriterBody.input a.ticket) ∧
      (∀ j, SignerTimeline.Event.exposeKey a.ticket.key ∉ (MultiSigner.events r.xs).take j) ∧
      project enc chain r = reconstruct i (r.d.users a.ticket.key).account
        a.ticket.signature.root (r.calls.map method) ∧
      verify files codes table ctx states i enc m protect limit d w ctx.network query fees s names lit 1 captures
        (publicInput r xs) (reconstruct i (r.d.users a.ticket.key).account
          a.ticket.signature.root (r.calls.map method)) tr = true := by
  have done := pass
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at done
  obtain ⟨v,cs,rs,log,call,a,req,cert,one,routes⟩ :=
    NativeC10Invocation.accepted ok selectors h events ready valid start prior aligned seen done.2
  have backed := NativeC10Backed.history ok hashes cert done.1.2
  have net := network ok hashes cert one done.1.1
  obtain ⟨safe,front,rest,cut,sent,_⟩ := NativeC10Disclosure.released one
  have eq := NativeC10Disclosure.fields one h.capture.count
  have attempts : count r.xs = 1 := by rw [count,one.one]; rfl
  rw [attempts,eq,net.signed.symm.trans net.registry] at pass
  exact ⟨v,cs,rs,log,call,a,req,front,rest,cert,one,routes,backed,net,cut,sent,safe,eq,pass⟩

theorem independent (net : r.d.network = u.d.network)
    (same : CodeC10HostPrivacy.SamePublic r u xs ys)
    (targets : project enc chain r = project enc chain u)
    (attempts : count r.xs = count u.xs) :
    verify files codes table ctx states i enc m protect limit d w r.d.network query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr =
    verify files codes table ctx states i enc m protect limit d w u.d.network query fees s names lit
      (count u.xs) captures (publicInput u ys) (project enc chain u) tr := by
  have obs : publicInput r xs = publicInput u ys := by
    simp only [publicInput,same.1,same.2.1,same.2.2]
  rw [obs,targets,attempts,net]

end SoraSwap.NativeC10Registered

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Journal
import NativeC10Revocation

/-!
Verify one deployed principal batch. The base observation check binds
the public execution and the protected balance policy. Live checks use
the retained root, directory, world projection and signed target fields.
-/
namespace SoraSwap.NativeC10Deployment
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Audit (Prefixes)
open NativeC10Privacy (View)
open NativeC10Protection (Protected)
open NativeC10Authority (Invocation)
open NativeC10Live (Audited Observe)
open NativeC10Gate (gate project Evidence)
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

def verify (i : Invocation) (read : Observe) (m : Layout n)
    (protect : AccountId → Bool) (limit : AssetKey → Nat) (d : Domains) (w : Store)
    (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals)
    (p : Public n) (data : Evidence) (tr : View n) :=
  NativeC10Verification.verify m protect limit d w query fees s names lit p tr &&
    decide (data.requests.length = p.journal.length ∧ data.methods.length = p.journal.length) &&
    NativeC10Live.verify i read (gate i data) m d w tr.host.rows

structure Certified (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (i : Invocation) (read : Observe) (m : Layout n) (protect : AccountId → Bool)
    (limit : AssetKey → Nat) (d : Domains) (w v : Store)
    (enc : Encoding) (chain : UInt16) (r : Run n Word) (xs : List (Input n))
    (tr : View n) (cs : List Call) (rs : List Row) (log : List LedgerEvent) : Prop where
  selectors : CodeC10Selectors.Verified files bundle i.catalog
  visible : tr.outcome = some ⟨none,log⟩
  settled : NativeC10Transaction.settle m d w tr.host.rows = some (v,⟨none,log⟩)
  history : Prefixes m d w v r.s (MultiSigner.ledger r.s r.xs) tr.host.rows (ops r) cs rs
  final : v.consistent
  people : rs.map Row.actor = xs.map (fun y => AccountId.mk (stamp y.origin).authority)
  recorded : log = trace (segments rs)
  protectedKeys : Protected m protect limit w v (ops r) rs log
  live : Audited i read (gate i (project enc chain r)) m d w tr.host.rows cs rs v
  atRow : ∀ before row after, journal r.s r.xs = before ++ row :: after →
    ∃ event e left right pre c post early native late x y,
      r.calls[before.length]? = some event ∧ CodeC10Events.Valid files event ∧
      tr.host.rows = left ++ e :: right ∧ left.length = before.length ∧
      cs = pre ++ c :: post ∧ rs = early ++ native :: late ∧ early.length = before.length ∧
      NativeC10Journal.Position i read enc chain m d w r before row after event e pre c native x y

variable {i : Invocation} {read : Observe} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w v : Store} {tr : View n} {limit : AssetKey → Nat}
  {protect : AccountId → Bool} {cs : List Call} {rs : List Row} {log : List LedgerEvent}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r u : Run n Word} {xs ys : List (Input n)}
  {s : State n} {fees : Pricing n} {query : Option Catalog}

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (pass : verify i read m protect limit d w query fees s names lit
      (publicInput r xs) (project enc chain r) tr = true) :
    ∃ v cs rs log, Certified files bundle i read m protect limit d w v enc chain r xs tr cs rs log := by
  simp only [verify,Bool.and_eq_true] at pass
  obtain ⟨v,cs,rs,log,seen,settled,all,final,people,recorded,policy⟩ :=
    NativeC10Verification.accepted ok h events ready valid start prior aligned pass.1.1
  have live := (NativeC10Live.verified all.all).mp pass.2
  refine ⟨v,cs,rs,log,selectors,seen,settled,all,final,people,recorded,policy,live,?_⟩
  have eq := NativeC10Verification.recovered pass.1.1
  unfold NativeC10Verification.recover at eq
  obtain ⟨os,ordered,matchInput⟩ := Option.bind_eq_some_iff.mp eq
  have actual := congrArg Public.journal (Option.some.inj matchInput)
  have length := congrArg (fun p => p.tags.length) (Option.some.inj matchInput)
  simp only [publicInput,CodeC10HostPrivacy.stamps,List.length_map] at length
  have count : tr.host.rows.length = (journal r.s r.xs).length := by
    rw [length,← h.capture.count,← events,List.length_map]
  change os = ops r at actual
  rw [actual] at ordered
  exact fun _ _ _ cut => NativeC10Journal.atRow ok all.endState ordered h count live cut

/-- A registration, mint or burn has an instance-scoped AssetOps grant
on both sides of the actual native step, including at the last index. -/
theorem Certified.issuance
    (cert : Certified files bundle i read m protect limit d w v enc chain r xs tr cs rs log)
    {before row after} (cut : journal r.s r.xs = before ++ row :: after)
    (supply : AssetTrace.kind row.op.action ≠ .transfer) :
    ∃ event e pre c native x y path leaf,
      NativeC10Journal.Position i read enc chain m d w r before row after event e pre c native x y ∧
      NativeC10Authority.path i e.origin = some (path ++ [leaf]) ∧
      leaf.auth = .permission "AssetOps" ∧
      NativeC10Grants.Granted (read before.length x).grants leaf.caller
        (.instanceGrant leaf.address "AssetOps") ∧
      NativeC10Grants.Granted (read (before.length+1) y).grants leaf.caller
        (.instanceGrant leaf.address "AssetOps") ∧
      NativeC10Selection.method event ∈ AssetAccess.issuers (AssetTrace.kind row.op.action) ∧
      (read before.length x).binding leaf.address =
        (read (before.length+1) y).binding leaf.address := by
  obtain ⟨event,e,_,_,pre,c,_,_,native,_,x,y,_,valid,_,_,_,_,_,pos⟩ := cert.atRow _ _ _ cut
  obtain ⟨trail,leaf,path,_,_⟩ := pos.first.leaf
  have op := pos.operation.2.1
  have different : event.card.op ≠ .transfer := by rw [op]; exact supply
  have first := pos.first.issuance cert.selectors valid different path
  have last := pos.last.issuance cert.selectors valid different path
  obtain ⟨_,_,_,binding,_⟩ := pos.first.authorized.rechecked pos.last.authorized path
  exact ⟨event,e,pre,c,native,x,y,trail,leaf,pos,path,first.1,first.2.1,last.2.1,
    op ▸ first.2.2,binding⟩

/-- The entrypoint checks use the public signer targets and writer names,
which are additional observable fields beyond the bare receipt. -/
theorem independent
    (same : CodeC10HostPrivacy.SamePublic r u xs ys)
    (targets : project enc chain r = project enc chain u) :
    verify i read m protect limit d w query fees s names lit
      (publicInput r xs) (project enc chain r) tr =
    verify i read m protect limit d w query fees s names lit
      (publicInput u ys) (project enc chain u) tr := by
  have p : publicInput r xs = publicInput u ys := by
    simp only [publicInput,same.1,same.2.1,same.2.2]
  rw [targets,p]

theorem Certified.committed
    (cert : Certified files bundle i read m protect limit d w v enc chain r xs tr cs rs log) :
    NativeC10Revocation.commit i read (gate i (project enc chain r)) m d w tr.host.rows =
      (v,some ⟨none,log⟩) := by
  rw [cert.recorded]
  exact NativeC10Revocation.committed cert.history.all cert.live

end SoraSwap.NativeC10Deployment

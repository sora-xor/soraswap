/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ReceiptOutput
import SoraSwap.CodeC10SaleHelper

/-! Refine a released C10 receipt to one sale creation. The receipt
and sale projection must agree on the opening ledger. Only the projected
bytes are a candidate for release. The sale state, native effects and
the witnesses below are private verification data. -/
namespace SoraSwap.NativeC10Sale
open NativeC10ReceiptOutput (recorded publish Plan Released)
open CodeC10SaleOrder (Order)
open CodeC10Sale (Issued remainder)
open SaleIssuance (Terms)
open SaleIssuance.Projection (issue)
open SalePosted (Manager Ready)
open NativeC10Routing (Domains registration)
open NativeC10Handlers (Handled)
open CodeC10HostQueue (Effect)
open NativeC10Host (key)
open NativeC10Settlement (Settlement tagged)
open NativePosting (auxiliary extras)
open Native (credit debit)
open NativeProgram (Call Store)
open NativeScale (Layout Matches)

variable {n : Nat} {u : Terms n} {m : Layout n} {d : Domains} {home : String}
  {w v : Store} {rows : List (Effect n)} {cs : List Call} {rs : List NativeDirect.Row}
  {l t : Ledger.State n}

def Commands (m : Layout n) (d : Domains) (home : String) (u : Terms n) (cs : List Call) :=
  ∃ domain issuer minter, d home = some domain ∧
    let first := [Call.register issuer (registration (m.id u.token) domain) none,
      Call.mint minter (key m u.token u.factory) u.supply]
    if remainder u = 0 then cs = first
    else ∃ payer, cs = first ++ [.transfer payer (key m u.token u.factory)
      (key m u.token u.treasury).account (remainder u)]

theorem dispatched (order : Order home u rows) (ok : Handled m d w rows cs rs v) :
    Commands m d home u cs := by
  have calls := ok.exact.1
  cases order with
  | kept a b zero =>
    simp [NativeC10Handlers.calls,List.mapM_cons,NativeC10Routing.dispatch,
      Option.bind_eq_some_iff] at calls
    obtain ⟨_,⟨a₁,a₂,seen,rfl⟩,rfl⟩ := calls
    exact ⟨(a₁,a₂),⟨a.authority⟩,⟨b.authority⟩,seen,by simp only [zero,ite_true]; rfl⟩
  | sent a b g pos =>
    simp [NativeC10Handlers.calls,List.mapM_cons,NativeC10Routing.dispatch,
      Option.bind_eq_some_iff] at calls
    obtain ⟨_,⟨a₁,a₂,seen,rfl⟩,rfl⟩ := calls
    exact ⟨(a₁,a₂),⟨a.authority⟩,⟨b.authority⟩,seen,by simp only [Nat.ne_of_gt pos,ite_false]; exact ⟨⟨g.authority⟩,rfl⟩⟩

theorem scale (order : Order home u rows) (ok : Handled m d w rows cs rs v)
    (book : Settlement m w v t (issue u) rs) : m.spec u.token = ⟨some 28⟩ := by
  have eq := ok.exact.2.2.2
  have posted := book.ordered
  rw [tagged,NativePosting.selected_mark] at posted
  rw [posted] at eq
  cases order <;>
    simp [NativeC10Host.translate,List.mapM_cons,NativeC10Host.event,issue,NativeScale.Layout.event] at eq
  · exact eq.1.symm
  · exact eq.1.symm

/-- The handler ledger includes ancillary fees and burns in their
original order. Reconcile them instead of assuming they vanish. -/
def wallet (m : Layout n) (w v : Store) (rs : List NativeDirect.Row) (u : Terms n)
    (i : Fin n) (amount : Nat) :=
  let k := m.key u.token i
  v.numeric.ledger.amount k + auxiliary debit k w.numeric.ledger (tagged rs) =
    amount + auxiliary credit k w.numeric.ledger (tagged rs)

structure Balances (m : Layout n) (w v : Store) (rs : List NativeDirect.Row) (u : Terms n) : Prop where
  definition : v.numeric.ledger.spec (m.id u.token) = some ⟨some 28⟩
  consumed : v.numeric.fam.mintability (m.id u.token) = .never
  issued : v.numeric.ledger.supply (m.id u.token) + Iroha.burnedBy (m.id u.token) (extras (tagged rs)) =
    u.supply
  noExtra : Iroha.mintedBy (m.id u.token) (extras (tagged rs)) = 0
  factory : wallet m w v rs u u.factory (u.claims + u.seed)
  treasury : wallet m w v rs u u.treasury (remainder u)
  elsewhere : ∀ i, i ≠ u.factory → i ≠ u.treasury → wallet m w v rs u i 0

theorem balances (order : Order home u rows) (ok : Handled m d w rows cs rs v)
    (book : Settlement m w v t (issue u) rs) (sold : Issued u l t) :
    Balances m w v rs u := by
  refine ⟨?_,?_,?_,book.noMint _,?_,?_,?_⟩
  · rw [book.definitions,sold.closed,NativeScale.Layout.visible,scale order ok book]
    rfl
  · have fixed := book.mintPolicy u.token
    rw [sold.closed] at fixed
    exact fixed
  · rw [book.supply,sold.supply]
  · rw [← sold.held]
    exact book.wallets _ _
  · rw [← sold.paid]
    exact book.wallets _ _
  · intro i x y
    rw [← sold.other i x y]
    exact book.wallets _ _

open CodeC10ChildTree (Choice Env)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Literals)
open SigningFiles (Bytes)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled paths)
open CodeC10ArgumentBrowser (Seed)
open IdSyntax (Profile)
open NativeC10ChildReceipt (Transcript Source)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}

open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)

open NativeC10PriceReceipt (Priced)

open NativeC10HostReceipt (fromRows)
open CodeC10ChildJournal (Observation)

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices : List Choice}
    {tr : View n}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

variable {c : Manager n} {start z : SalePosted.State n}

theorem retained (coverage : CodeC10Coverage.Verified env.files env.bundle env.table)
    (audit : CodeC10Exposure.Checked env.files env.bundle names lit (t.record xs))
    (valid : Valid change s.queued)
    (pass : fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a))
    (actual : NativeC10Privacy.observe m d w query (production fees) s xs = some tr)
    {id call approval}
    (sale : CodeC10Sale.Result c start z (t.record xs) names lit call approval id) :
    Order (c.domain id) (c.factory.terms id) tr.host.rows ∧
      tr.host.packets = CodeC10Sale.packets names lit (c.domain id) (c.factory.terms id) := by
  have ok := (NativeC10HostReceipt.rows.mp pass).2
  have build := (NativeC10HostReceipt.accepted.mp ok).1
  have prepared := CodeC10HostBuild.preparedInputs build
  have shape := CodeC10SaleOrder.ordered coverage audit (xs := xs) rfl sale
  have predicted := actual
  rw [NativeC10Privacy.predict coverage audit rfl prepared valid] at predicted
  simp only [NativeC10Privacy.preview,CodeC10HostCapture.preview,Option.map_map] at predicted
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp predicted
  refine ⟨by rw [← eq]; exact shape,?_⟩
  simp only [NativeC10Privacy.observe,CodeC10HostCapture.actual,Option.map_map] at actual
  obtain ⟨⟨_,_⟩,_,same⟩ := Option.map_eq_some_iff.mp actual
  rw [← same]
  exact sale.packets

def release (c : Manager n) (start : SalePosted.State n)
    (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes :=
  (CodeC10Sale.check c start (recorded t es)).bind fun _ =>
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan

theorem accepted :
    release c start profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw ↔
      (∃ z, CodeC10Sale.check c start (recorded t es) = some z) ∧
      publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw := by
  simp only [release,Option.bind_eq_some_iff,exists_and_right]

theorem refused (bad : CodeC10Sale.check c start (recorded t es) = none) :
    release c start profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = none := by
  rw [release,bad]
  rfl

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes} {c : Manager n} {start : SalePosted.State n},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    Ready c start → t.s = start.ledger →
    release c start profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw →
    ∃ xs a v cs rs log call approval req z id,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      NativeC10Privacy.observe m d w query (production fees) s xs = some tr ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      Released profile chain a.1.1 (t.record xs) tr plan approval.ticket raw ∧
      CodeC10Sale.Result c start z (t.record xs) names lit call approval id ∧
      Order (c.domain id) (c.factory.terms id) tr.host.rows ∧
      tr.host.packets = CodeC10Sale.packets names lit (c.domain id) (c.factory.terms id) ∧
      Commands m d (c.domain id) (c.factory.terms id) cs ∧
      Balances m w v rs (c.factory.terms id) ∧
      CodeC10SaleHelper.Settles files (c.factory.terms id) call.inv.auth t.s (MultiSigner.ledger t.s t.xs)

theorem sound {files codes bundle table catalog messages}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (images : CodeC10Guarded.Bundle files)
    (cert : NativeC10ReceiptOutput.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw c start env
    exactCatalog src valid initial prior aligned ready startEq pass
  obtain ⟨⟨z,checked⟩,released⟩ := accepted.mp pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,actual,visible,rec,settled,origins,output⟩ :=
    cert exactCatalog src valid initial prior aligned released
  have eq : t.record xs = recorded t es := by
    simp only [NativeC10ChildReceipt.Transcript.record,recorded,
      (NativeC10HostReceipt.rowInputs rows).1]
  rw [← eq] at checked
  have browser := rec.receipt.browser
  obtain ⟨id,sale⟩ := CodeC10Sale.result coverage rec.checked rec.piece.postedOnce
    browser.approved browser.operations ready startEq checked
  obtain ⟨order,packets⟩ := retained (env := env) coverage rec.checked valid rows actual sale
  have history := rec.receipt.native.history
  have book := history.endState
  rw [sale.booked] at book
  have ran := browser.executed
  rw [← browser.operations,sale.booked] at ran
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,z,id,rows,actual,visible,rec,settled,origins,output,
    sale,order,packets,dispatched order history.all,balances order history.all book sale.allocation,
    CodeC10SaleHelper.settles images sale.allocation ran⟩

end SoraSwap.NativeC10Sale

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Stream
import SoraSwap.CodeC10WriterPrivacy
import SoraSwap.FundingReport

/-! A full writer release derives all field names from the same posted
request as the receipt. It retains the caller's additional restrictions. -/
namespace SoraSwap.NativeC10Writer
open CodeC10ChildTree (Choice Env)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Run Literals)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled paths)
open CodeC10ArgumentBrowser (Seed)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Transcript Source)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)

open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)

open CodeC10ChildJournal (Observation)

open NativeC10HostReceipt (fromRows)
open NativeC10ReceiptOutput (Plan Released render recorded)
open NativeC10MoveReceipt (Positions)
open NativeC10PriceReceipt (Priced)
open NativeC10Hub (extend protectAll)
open CodeC10WriterPrivacy (check Safe)
open MultiSigner (ledger)
open CodeC10Exposure (ops)
open AssetSignatures (all)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}

def release (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes :=
  (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr).bind
    (fun result => (render profile chain fuel t tr
      (protectAll plan (t.record result.1)) result).filter
      (check (t.record result.1) plan.forms (protectAll plan (t.record result.1)).keys))

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

theorem accepted :
    release profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw ↔
    ∃ xs a, fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      render profile chain fuel t tr (protectAll plan (t.record xs)) (xs,a) = some raw ∧
      check (t.record xs) plan.forms (protectAll plan (t.record xs)).keys raw = true := by
  simp only [release,Option.bind_eq_some_iff,Prod.exists,Option.filter_eq_some_iff]


def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    release profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw →
    ∃ xs a v cs rs log call approval req,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      NativeC10Privacy.observe m d w query (production fees) s xs = some tr ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      Released profile chain a.1.1 (t.record xs) tr (extend plan approval.ticket) approval.ticket raw ∧
      Positions files i (NativeC10Registry.observe files codes
        (NativeC10Payment.configured files codes ctx enc hist) enc states)
        enc chain m d w (t.record xs) tr cs rs call approval req ∧
      AssetABI.Complete bundle all ∧
      Safe profile chain plan.forms a.1.1.1 (t.record xs) approval.ticket raw ∧
      FundingReport.Report (t.record xs).s (ledger (t.record xs).s (t.record xs).xs) (ops (t.record xs))

set_option maxHeartbeats 1600000 in
theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10MoveReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,rows,rendered,acceptedPacket⟩ := accepted.mp pass
  have released := NativeC10ReceiptOutput.accepted.mpr ⟨xs,a,rows,rendered⟩
  obtain ⟨ys,b,v,cs,rs,log,call,approval,req,rows',actual,visible,rec,settled,origins,
    output,positions⟩ := cert exactCatalog src valid initial prior aligned released
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rows.symm.trans rows'))
  obtain ⟨_,_,_,_,_,_,stream⟩ := output.stream
  obtain ⟨_,loaded,typed,_⟩ := stream.arguments
  have posted := CodeC10IntervalOutput.restored loaded typed
  rw [protectAll,posted] at output stream acceptedPacket
  have paid := rec.receipt.browser.executed
  rw [← rec.receipt.browser.operations] at paid
  have abi : AssetABI.Complete bundle all := by
    rw [← rec.checked.entries]
    exact rec.checked.audit.source.abi
  obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp rec.receipt.browser.approved
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,actual,visible,rec,settled,origins,output,positions,
    abi,CodeC10WriterPrivacy.safe issued.valid abi stream.arguments acceptedPacket,
    FundingReport.report (FundingJournal.executed paid)⟩

end SoraSwap.NativeC10Writer

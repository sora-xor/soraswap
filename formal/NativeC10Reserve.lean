/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10MoveReceipt
import SoraSwap.CodeC10ReservePrivacy

/-! Publish a single cover funding response only after authenticating
both state records against an externally supplied pre-execution root.
The release uses the same profile, guest, policy and response bytes as
the native receipt and discloses neither opening. -/
namespace SoraSwap.NativeC10Reserve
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
open CodeC10ReservePrivacy (permit Private)
open CodeC10ReserveFunding (Result)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}
variable {root : StateRoot.Word} {ps : List StatePoint.Proof}

def release (root : StateRoot.Word) (ps : List StatePoint.Proof)
    (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes :=
  (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr).bind
    (fun result => (render profile chain fuel t tr plan result).filter
      (permit profile chain result.2.1.1.1 (t.record result.1) ms root ps plan.forms))

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

theorem accepted :
    release root ps profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw ↔
    ∃ xs a, fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      render profile chain fuel t tr plan (xs,a) = some raw ∧
      permit profile chain a.1.1.1 (t.record xs) ms root ps plan.forms raw = true := by
  simp only [release,Option.bind_eq_some_iff,Prod.exists,Option.filter_eq_some_iff]

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes}
    {db : StatePoint.Store} {ps : List StatePoint.Proof},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    StatePoint.size db < 2^64 → ¬ StateJournal.ConflictAt db ps →
    release (StatePoint.commitment db) ps profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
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
      Released profile chain a.1.1 (t.record xs) tr plan approval.ticket raw ∧
      Positions files i (NativeC10Registry.observe files codes
        (NativeC10Payment.configured files codes ctx enc hist) enc states)
        enc chain m d w (t.record xs) tr cs rs call approval req ∧
      ∃ reading p src dst asset q, ms = [reading] ∧
        Result files profile chain a.1.1.1 (t.record xs) reading.policy db ps approval.ticket p
          call.inv.auth src dst asset q ∧
        Private profile chain plan.forms approval.ticket [("amount",.quantity q)] p raw

set_option maxHeartbeats 1600000 in
theorem sound {files codes bundle table catalog messages}
    (images : CodeC10Moves.Bundle files)
    (cert : NativeC10MoveReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw db ps env
    exactCatalog src valid initial prior aligned fits safe pass
  obtain ⟨xs,a,rows,rendered,acceptedPacket⟩ := accepted.mp pass
  have released := NativeC10ReceiptOutput.accepted.mpr ⟨xs,a,rows,rendered⟩
  obtain ⟨ys,b,v,cs,rs,log,call,approval,req,rows',actual,visible,rec,settled,origins,
    output,positions⟩ := cert exactCatalog src valid initial prior aligned released
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rows.symm.trans rows'))
  refine ⟨xs,a,v,cs,rs,log,call,approval,req,rows,actual,visible,rec,settled,origins,output,
    positions,?_⟩
  obtain ⟨reading,tag,vs,p,onlyOne,posted,verified,privateBytes⟩ :=
    CodeC10ReservePrivacy.permitted.mp acceptedPacket
  obtain ⟨_,_,_,_,_,_,stream⟩ := output.stream
  obtain ⟨_,loaded,typed,_⟩ := stream.arguments
  have signed := CodeC10IntervalOutput.restored loaded typed
  cases (Prod.mk.inj (Option.some.inj (signed.symm.trans posted))).1
  have paid := rec.receipt.browser.executed
  rw [← rec.receipt.browser.operations] at paid
  obtain ⟨sender,dst,asset,q,whole⟩ :=
    CodeC10ReserveFunding.result images fits safe signed verified paid
  cases (Prod.mk.inj (Option.some.inj (whole.bound.amount.symm.trans posted))).2
  exact ⟨reading,p,sender,dst,asset,q,onlyOne,whole,privateBytes⟩

end SoraSwap.NativeC10Reserve

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Single
import NativeC10Route

/-!
A single-request receipt with a nested site capture at every operation.
Recheck the call table against the same live worlds used for dispatch.
-/
namespace SoraSwap.NativeC10Invocation
open NativeC10Deployment (Certified)
open NativeC10Route (Site Reached Proven gate)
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

def verify (files : List CodeC10Policy.Loaded) (table : CodeC10Dispatch.Table)
    (i : Invocation) (read : Observe) (m : Layout n)
    (protect : AccountId → Bool) (limit : AssetKey → Nat) (d : Domains) (w : Store)
    (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals)
    (attempts : Nat) (captures : List (List Site)) (p : Public n) (data : Evidence) (tr : View n) :=
  NativeC10Single.check attempts p.journal &&
    NativeC10Deployment.verify i read m protect limit d w query fees s names lit p data tr &&
    decide (captures.length = tr.host.rows.length) &&
    NativeC10Live.verify i read (gate files table i captures) m d w tr.host.rows

variable {i : Invocation} {read : Observe} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w v : Store} {tr : View n} {limit : AssetKey → Nat}
  {protect : AccountId → Bool} {cs : List Call} {rs : List Row} {log : List LedgerEvent}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r u : Run n Word} {xs ys : List (Input n)}
  {s : State n} {fees : Pricing n} {query : Option Catalog}

  {captures : List (List Site)}

def Joined (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (i : Invocation) (read : Observe) (m : Layout n)
    (d : Domains) (w : Store) (enc : Encoding) (chain : UInt16) (r : Run n Word)
    (captures : List (List Site)) :=
  ∀ before row after, journal r.s r.xs = before ++ row :: after →
    ∃ event e pre c native x y hs rest a file root,
      r.calls[before.length]? = some event ∧ captures[before.length]? = some hs ∧
      NativeC10Journal.Position i read enc chain m d w r before row after event e pre c native x y ∧
      path i e.origin = some (i.root :: rest) ∧ a.name = row.entry.name ∧
      CodeTrace.Permission bundle a event.card.op ∧
      Proven files bundle table i.catalog (read before.length x) i.root rest hs event a file root ∧
      Proven files bundle table i.catalog (read (before.length+1) y) i.root rest hs event a file root

theorem joined (ok : CodeC10Coverage.Verified files bundle table)
    (cert : Certified files bundle i read m protect limit d w v enc chain r xs tr cs rs log)
    (seen : ∀ hs ∈ captures, ∀ h ∈ hs, Reached files h)
    (len : captures.length = tr.host.rows.length)
    (audit : Audited i read (gate files table i captures) m d w tr.host.rows cs rs v) :
    Joined files bundle table i read m d w enc chain r captures := by
  intro before row after cut
  obtain ⟨event,e,left,right,pre,c,post,_,native,_,x,y,found,valid,split,l,steps,_,_,pos⟩ :=
    cert.atRow _ _ _ cut
  have lt : before.length < captures.length := by
    rw [len,split,List.length_append,List.length_cons,l]
    omega
  have get : captures[before.length]? = some captures[before.length] := List.getElem?_eq_getElem lt
  generalize captures[before.length] = hs at get
  obtain ⟨x',y',c',_,pre',post',_,_,steps',_,front,_,prior,hit,step,first,last,_⟩ :=
    audit.each.position split
  have same := List.append_inj_left (steps'.symm.trans steps) (front.trans (l.trans pos.order.symm))
  subst pre'
  cases prior.symm.trans pos.prior
  cases hit.symm.trans pos.dispatched
  cases step.ok.symm.trans pos.step.ok
  simp only [Nat.zero_add,l] at first last
  have evidence := seen hs (List.mem_of_getElem? get)
  have chainOK := ok.delivery.chain
  obtain ⟨rest,a,file,root,trail,p,permitted⟩ :=
    NativeC10Route.identified chainOK cert.selectors valid pos.first get evidence first.2
  obtain ⟨rest',b,file',root',trail',q,_⟩ :=
    NativeC10Route.identified chainOK cert.selectors valid pos.last get evidence last.2
  cases Option.some.inj (trail'.symm.trans trail)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rc,beforeOK,afterOK⟩ := pos.signed
  have name := (Option.some.inj (p.here.2.1.symm.trans beforeOK.name)).trans rc.name
  have sameName := (Option.some.inj (q.here.2.1.symm.trans afterOK.name)).trans rc.name
  have id := CodeC10Selectors.unique cert.selectors.names q.here.1 p.here.1
    (sameName.trans name.symm)
  subst b
  obtain ⟨rfl,rfl⟩ := CodeC10Chain.identify chainOK q.place p.place
  exact ⟨event,e,pre,c,native,x,y,hs,rest,a,_,_,found,get,pos,trail,name,permitted,p,q⟩

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (seen : ∀ hs ∈ captures, ∀ h ∈ hs, Reached files h)
    (pass : verify files table i read m protect limit d w query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr = true) :
    ∃ v cs rs log call a req,
      Certified files bundle i read m protect limit d w v enc chain r xs tr cs rs log ∧
      Single i read enc chain m d w r call a req ∧
      Joined files bundle table i read m d w enc chain r captures := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨v,cs,rs,log,cert⟩ := NativeC10Deployment.accepted ok selectors h events ready valid
    start prior aligned pass.1.1.2
  obtain ⟨call,a,req,single⟩ := NativeC10Single.certified cert pass.1.1.1
  have audit := (NativeC10Live.verified cert.history.all).mp pass.2
  exact ⟨v,cs,rs,log,call,a,req,cert,single,joined ok cert seen pass.1.2 audit⟩

/-- Attempts and site lists are public inputs to this stricter verifier.
No private request body or signing seed is needed for the decision. -/
theorem independent (same : CodeC10HostPrivacy.SamePublic r u xs ys)
    (targets : project enc chain r = project enc chain u)
    (attempts : count r.xs = count u.xs) :
    verify files table i read m protect limit d w query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr =
    verify files table i read m protect limit d w query fees s names lit
      (count u.xs) captures (publicInput u ys) (project enc chain u) tr := by
  have obs : publicInput r xs = publicInput u ys := by
    simp only [publicInput,same.1,same.2.1,same.2.2]
  rw [obs,targets,attempts]

end SoraSwap.NativeC10Invocation

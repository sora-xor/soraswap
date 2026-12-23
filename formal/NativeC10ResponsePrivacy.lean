/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10AccountStream

/-!
Compare the bytes of successful responses with the same public effects
and selected presentation. The runs may have unrelated populations,
credentials, approval histories and diagnostic captures. A refusal
remains observable and may depend on the disclosure policy.
-/
namespace SoraSwap.NativeC10ResponsePrivacy
set_option autoImplicit false
open NativeC10PrincipalOutput (Audit)
open NativeC10ReceiptOutput (Plan recorded)
open NativeC10ChildReceipt (Transcript)
open NativeC10PriceReceipt (Priced)
open CodeC10GuestDisclosure (stream)
open CodeC10HostQueue (Input)
open CodePublicFrame (Names)
open IdSyntax (Profile)
open SigningFiles (Bytes)
open CodeC10ChildTree (Choice)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open CodeC10HostQueue (change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Literals)
open CodeC10ArgumentBrowser (Seed)
open NativeC10Privacy (View)
open NativeProgram (Store)
open CodeC10HostQueue (State Pricing)
open CodeC10ChildTree (Env)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)
open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceSchedule (production)
open CodeC10PriceDebit (Reading)
open NativeC10ChildReceipt (Source)
open NativeC10HostReceipt (fromRows)
open NativeScale (Layout Matches)
open CodeC10ChildJournal (Observation)

open NativeC10Privacy (observe select)
open NativeC10ReceiptOutput (Released)
open CodeC10HostPrivacy (SamePublic stamps)
open CodeC10GuestDisclosure (contents)
open CodeC10HostBatch (prepared)
open CodeC10Dispatch (Table)
open CodeC10Exposure (Checked)

variable {n : Nat}

structure Result (n : Nat) where
  t : Transcript n
  xs : List (Input n)
  priced : Priced
  tr : View n
  plan : Plan n
  raw : Bytes

def guest (x : Result n) := x.priced.1.1.1.done.map contents

/-- The guest result is public. Read boundaries, credentials and
    private text lists are absent from this comparison. -/
structure Agree (x y : Result n) : Prop where
  effects : SamePublic (x.t.record x.xs) (y.t.record y.xs) x.xs y.xs
  returned : guest x = guest y
  codec : x.plan.codec = y.plan.codec
  before : x.plan.before = y.plan.before
  after : x.plan.after = y.plan.after

def render (x : Result n) (view : View n) : Option Bytes := do
  let left ← select x.plan.codec view x.plan.before
  let right ← select x.plan.codec view x.plan.after
  let result ← guest x
  return left ++ (result ++ right)

/-- Compute the candidate from public effects without trusting a
    submitted native view or a submitted response. This stage precedes
    any decision to disclose the candidate. -/
def candidate (m : Layout n) (d : Domains) (w : Store) (query : Option Catalog)
    (fees : Pricing n) (s : State n) (x : Result n) : Option Bytes :=
  (observe m d w query (production fees) s x.xs).bind (render x)

structure Observed (files : List Loaded) (bundle : List AssetAccess.Entry)
    (names : Names n) (lit : Literals) (m : Layout n) (d : Domains) (w : Store)
    (query : Option Catalog) (fees : Pricing n) (s : State n) (x : Result n) : Prop where
  source : Checked files bundle names lit (x.t.record x.xs)
  ready : prepared x.t.d.resolve x.xs
  actual : observe m d w query (production fees) s x.xs = some x.tr
  bytes : render x x.tr = some x.raw
  readback : stream x.plan.reads = x.raw

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
    {names : Names n} {lit : Literals} {m : Layout n} {d : Domains} {w : Store}
    {query : Option Catalog} {fees : Pricing n} {s : State n} {x y : Result n}

theorem rendered {p : Profile} {chain : UInt16} {ticket : AssetIntent.Ticket}
    (proof : Released p chain x.priced.1.1 (x.t.record x.xs) x.tr x.plan ticket x.raw) :
    render x x.tr = some x.raw := by
  obtain ⟨front,back,l,r,_,_,safe⟩ := proof.stream
  obtain ⟨store,done,eq⟩ := safe.exact
  simp [render,l,r,guest,done,eq]

theorem projected (coverage : CodeC10Coverage.Verified files bundle table)
    (valid : Valid change s.queued) (left : Checked files bundle names lit (x.t.record x.xs))
    (right : Checked files bundle names lit (y.t.record y.xs))
    (l : prepared x.t.d.resolve x.xs) (r : prepared y.t.d.resolve y.xs)
    (eq : Agree x y) :
    (∀ i, observe m d w query (production fees) s (x.xs.take i) =
        observe m d w query (production fees) s (y.xs.take i)) ∧
    observe m d w query (production fees) s x.xs =
        observe m d w query (production fees) s y.xs ∧
    candidate m d w query fees s x = candidate m d w query fees s y := by
  have cuts := NativeC10Privacy.independent (m := m) (d := d) (w := w) (query := query)
    (fees := production fees) coverage left right rfl rfl l r valid eq.effects
  have size : x.xs.length = y.xs.length := by
    simpa only [stamps,List.length_map] using congrArg List.length eq.effects.1
  have full := cuts x.xs.length
  rw [List.take_length,size,List.take_length] at full
  have output : render x = render y := by
    funext view
    unfold render
    rw [eq.returned,eq.codec,eq.before,eq.after]
  exact ⟨cuts,full,by rw [candidate,candidate,output,full]⟩

def Equal (m : Layout n) (d : Domains) (w : Store) (query : Option Catalog)
    (fees : Pricing n) (s : State n) (x y : Result n) :=
  (∀ i, observe m d w query (production fees) s (x.xs.take i) =
        observe m d w query (production fees) s (y.xs.take i)) ∧
  x.tr = y.tr ∧ x.raw = y.raw ∧ stream x.plan.reads = stream y.plan.reads

theorem same (coverage : CodeC10Coverage.Verified files bundle table)
    (valid : Valid change s.queued) (left : Observed files bundle names lit m d w query fees s x)
    (right : Observed files bundle names lit m d w query fees s y) (eq : Agree x y) :
    Equal m d w query fees s x y := by
  obtain ⟨cuts,full,output⟩ := projected (m := m) (d := d) (w := w) (query := query)
    (fees := fees) coverage valid left.source right.source left.ready right.ready eq
  rw [left.actual,right.actual] at full
  simp only [candidate,left.actual,right.actual,Option.bind_some,left.bytes,right.bytes,
    Option.some.injEq] at output
  exact ⟨cuts,Option.some.inj full,output,left.readback.trans (output.trans right.readback.symm)⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : NativeProgram.Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {audit : Audit} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    NativeScale.Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    NativeC10AccountOutput.publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = some raw →
    ∃ xs a,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      let x : Result n := ⟨t,xs,a,tr,plan,raw⟩
      Observed files bundle names lit m d w query fees s x ∧
      ∀ y, Observed files bundle names lit m d w query fees s y → Agree x y →
        Equal m d w query fees s x y

theorem sound {files codes bundle table catalog messages}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (cert : NativeC10AccountStream.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,_,_,_,_,_,_,_,rows,_,rec,_,_,_,_,proof,_,_,_⟩ :=
    cert exactCatalog src valid initial prior aligned pass
  have checked : Observed files bundle names lit m d w query fees s ⟨t,xs,a,tr,plan,raw⟩ :=
    ⟨rec.checked,proof.ready,NativeC10ReceiptOutput.observed coverage rec.checked valid rows,
      rendered (x := ⟨t,xs,a,tr,plan,raw⟩) proof.release,proof.release.reads.2⟩
  exact ⟨xs,a,rows,checked,fun _ other agree => same coverage valid checked other agree⟩

end SoraSwap.NativeC10ResponsePrivacy

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10PriceReceipt
import SoraSwap.CodeC10HostEffects

/-! Reconstruct every host decoder from the signed guest and its child
tree. Inputs and intermediate receipts contain private state. Only the
projected result is used by the isolation theorem. -/
namespace SoraSwap.NativeC10HostReceipt
open CodeC10ChildTree (Choice Env Output Complete)
open CodeC10ChildLaunch (Registry)
open NativeC10ArgumentReceipt (Issued)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestJournal (Effects)
open NativeC10GuestReceipt (Live)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site)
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
open CodeC10ByteAudit (Evidence)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled ProtectedOutput endpoint paths)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentPayment (reissue)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Pair Transcript Source Equivalent)
open CodeC10DeliveryTree (Hint Delivered)
open CodeC10ChildIsolation (Parallel)
open NativeC10RollbackReceipt (Original Retained)
open CodeC10ReturnTree (Trace Bill Passed)
open CodeC10MemoryPort (Mirrors)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}
    {x y : Option Pair}

open CodeC10CallRestrictions (Added)
open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading Payment)
open CodeC10PriceSchedule (production)
open CodeC10PriceReplay (host)
open CodeC10PriceReceipt (cost)

open CodeC10HostBuild (Sample build)
open NativeC10PriceReceipt (Priced EquivalentPrice showPrice)

def record (t : Transcript n) (samples : List Sample) : Run n Word :=
  ⟨t.p,t.s,t.xs,t.d,t.m,t.ticks,samples.map Sample.event⟩

def verify (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (samples : List Sample) (tr : View n) : Option (List (Input n) × Priced) := do
  let r := record t samples
  let j ← CodeC10ArgumentSelection.start profile chain r.d.users e r.s r.xs
  let out ← CodeC10ChildTree.run env fuel j choices
  guard (CodeC10ChildJournal.compare out.principals r.calls)
  let xs ← build profile chain r.d.resolve fuel j out.children (ms.map Reading.policy) samples
  guard (NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain m
    protect limit strict d w query (production fees) s names lit j out.principals r xs tr)
  let price ← NativeC10PriceReceipt.verify profile env fuel hints ss rules ms chain t xs (some (j,out))
  return (xs,price)

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {samples : List Sample} {a : Priced}

theorem original (ok : NativeC10PriceReceipt.verify profile env fuel hints ss rules ms chain t xs x =
    some a) : x = some a.1.1 := by
  rcases a with ⟨⟨pair,bills⟩,prices⟩
  have next := (NativeC10PriceReceipt.accepted ok).1
  have prior := (NativeC10PrincipalReceipt.accepted next).1
  have bill := (NativeC10ReturnReceipt.baseline prior).1
  exact (NativeC10DeliveryReceipt.accepted (NativeC10ReturnReceipt.accepted bill).1).1

theorem captured {pair : Pair}
    (done : build profile chain t.d.resolve fuel pair.1 pair.2.children
      (ms.map Reading.policy) samples = some xs) : t.record xs = record t samples := by
  simp only [NativeC10ChildReceipt.Transcript.record,record,CodeC10HostBuild.events done]

theorem accepted :
    verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t samples tr = some (xs,a) ↔
    build profile chain t.d.resolve fuel a.1.1.1 a.1.1.2.children
      (ms.map Reading.policy) samples = some xs ∧
    NativeC10PriceReceipt.verify profile env fuel hints ss rules ms chain t xs
      (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit
        strict d w query (production fees) s names lit fuel choices t xs tr) = some a := by
  constructor
  · intro ok
    simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨j,started,out,ran,u,seen,items,done,v,gate,priced,price,rfl,rfl⟩ := ok
    have eq := Option.some.inj (original price)
    have recEq : t.record items = record t samples := captured (t := t) (pair := (j,out)) done
    refine ⟨by rw [← eq]; exact done,?_⟩
    have child : NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m
        protect limit strict d w query (production fees) s names lit fuel choices t items tr =
        some (j,out) := by
      simp only [NativeC10ChildReceipt.verify,recEq,bind,pure,Option.bind_eq_some_iff,
        Option.some.injEq]
      exact ⟨j,started,out,ran,u,seen,v,gate,rfl⟩
    rw [child]
    exact price
  · rintro ⟨done,price⟩
    have child := original price
    rw [child] at price
    have recEq := captured (t := t) (pair := a.1.1) done
    simp only [NativeC10ChildReceipt.verify,recEq,bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq] at child
    obtain ⟨j,started,out,ran,u,seen,v,gate,eq⟩ := child
    rw [← eq] at done price
    simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    exact ⟨j,started,out,ran,u,seen,xs,done,v,gate,a,price,rfl⟩

open CodeC10HostQueue (Effect Origin Stamp stamp)
open CodeC10ChildJournal (Observation)
open CodeC10HostBuild (sample)

/-- The active frame supplies the authority. Canonicalize the unused
sender to the caller. Only deployed calls with a grant can be recovered. -/
def recover (sender : Nat) : List Observation → List Stamp → Option (List Sample)
  | [],[] => some []
  | e::es,b::bs => do
    let origin : Origin := ⟨sender,b.active,b.grant⟩
    guard (b.active.isSome ∧ b.grant.isSome ∧ stamp origin = b)
    return ⟨e,origin⟩ :: (← recover sender es bs)
  | _,_ => none

def Framed (a : Sample) := a.origin.active.isSome = true ∧ a.origin.grant.isSome = true

variable {sender : Nat} {es : List Observation} {bs : List Stamp}

theorem recovered :
    recover sender es bs = some samples ↔
      samples.map Sample.event = es ∧ samples.map (fun a => stamp a.origin) = bs ∧
      ∀ a ∈ samples, a.origin.sender = sender ∧ Framed a := by
  induction es generalizing bs samples with
  | nil =>
    cases bs <;> cases samples <;> simp [recover]
  | cons e es ih =>
    cases bs with
    | nil => cases samples <;> simp [recover]
    | cons b bs =>
      constructor
      · intro ok
        simp only [recover,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨_,passedGuard,rest,done,rfl⟩ := ok
        unfold guard at passedGuard
        split at passedGuard
        case isFalse => contradiction
        rename_i h
        obtain ⟨active,grant,eq⟩ := h
        obtain ⟨events,tags,valid⟩ := ih.mp done
        refine ⟨by simp [events],by simp [eq,tags],?_⟩
        intro a mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact ⟨rfl,active,grant⟩
        · exact valid _ tail
      · rintro ⟨obs,tags,valid⟩
        cases samples with
        | nil => contradiction
        | cons a rest =>
          obtain ⟨rfl,events⟩ := List.cons.inj obs
          obtain ⟨rfl,stamps⟩ := List.cons.inj tags
          have done := ih.mpr ⟨events,stamps,fun _ hit => valid _ (List.mem_cons_of_mem _ hit)⟩
          obtain ⟨rfl,active,grant⟩ := valid a List.mem_cons_self
          rw [recover]
          simp [stamp,active,grant,guard,done]

def fromRows (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) : Option (List (Input n) × Priced) := do
  let samples ← recover i.caller.id es (tr.host.rows.map Effect.origin)
  verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t samples tr

theorem rows :
    fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ↔
    recover i.caller.id es (tr.host.rows.map Effect.origin) = some (xs.map sample) ∧
    verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t (xs.map sample) tr = some (xs,a) := by
  simp only [fromRows,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ys,ok,pass⟩
    have eq := (CodeC10HostBuild.built.mp (accepted.mp pass).1).1
    rw [eq]
    exact ⟨ok,pass⟩
  · rintro ⟨ok,pass⟩
    exact ⟨_,ok,pass⟩

theorem rowInputs
    (pass : fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a)) :
    xs.map Input.event = es ∧ xs.map (fun x => stamp x.origin) = tr.host.rows.map Effect.origin ∧
    ∀ x ∈ xs, x.origin.sender = i.caller.id ∧ Framed (sample x) := by
  obtain ⟨events,tags,frames⟩ := recovered.mp (rows.mp pass).1
  simp only [List.map_map] at events tags
  exact ⟨events,tags,fun x hit => frames _ (List.mem_map_of_mem hit)⟩

variable {r : Run n Word} {ps : List Principal} {call : MultiSigner.Call n}

/-- A settled receipt ties the captured stamps to precisely the retained
suffix. It excludes any older entries already present in the queue. -/
theorem retainedStamps (ok : Settled r xs ps s query fees call tr) :
    xs.map (fun x => stamp x.origin) = tr.host.rows.map Effect.origin := by
  obtain ⟨out,_,_,_,suffix,_,proof⟩ := ok
  rw [← suffix,CodeC10HostLimits.suffix,proof.retained,List.drop_left,proof.origins,List.map_map]
  rfl

/-- The native model checks each recovered origin against the opening
registry, including the root, the context, the grant trail and the marker.
The sender field cannot be inferred from a retained active frame. -/
structure Origins (files : List Loaded) (codes : List Nat) (ctx : Context) (hist : History)
    (states : Capture) (i : Invocation) (enc : Encoding) (w : Store)
    (tr : View n) (xs : List (Input n)) : Prop where
  stamps : xs.map (fun x => stamp x.origin) = tr.host.rows.map Effect.origin
  framed : ∀ x ∈ xs, Framed (sample x)
  authorized : ∀ x ∈ xs, NativeC10Authority.Authorized i
    (NativeC10Registry.observe files codes (NativeC10Payment.configured files codes ctx enc hist)
      enc states 0 w) (stamp x.origin)
  launch : ∀ x ∈ xs, NativeC10Admission.launch files codes
    (NativeC10Payment.configured files codes ctx enc hist) enc i (states 0 w) (stamp x.origin) = true

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
    {messages : List Bytes}

theorem origins {v cs rs log approval req}
    (rec : Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call approval req)
    (ok : Settled r xs ps s query fees call tr) :
    Origins files codes ctx hist states i enc w tr xs := by
  have tags := retainedStamps ok
  have hit (x : Input n) (mem : x ∈ xs) : ∃ row ∈ tr.host.rows, row.origin = stamp x.origin := by
    apply List.mem_map.mp
    rw [← tags]
    exact List.mem_map_of_mem mem
  have auth (x : Input n) (mem : x ∈ xs) : NativeC10Authority.Authorized i
      (NativeC10Registry.observe files codes (NativeC10Payment.configured files codes ctx enc hist)
        enc states 0 w) (stamp x.origin) := by
    obtain ⟨row,seen,eq⟩ := hit x mem
    rw [← eq]
    exact rec.receipt.native.live.queued row seen
  refine ⟨tags,?_,auth,?_⟩
  · intro x mem
    obtain ⟨_,_,_,_,active,grant,_⟩ := (auth x mem).leaf
    change (stamp x.origin).active.isSome = true ∧ (stamp x.origin).grant.isSome = true
    rw [active,grant]
    exact ⟨rfl,rfl⟩
  · intro x mem
    obtain ⟨row,seen,eq⟩ := hit x mem
    rw [← eq]
    exact rec.receipt.admission row seen

theorem rowsComplete
    (auth : Origins files codes ctx hist states i enc w tr xs)
    (pass : verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t samples tr = some (xs,a)) :
    fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ↔
    xs.map Input.event = es ∧ ∀ x ∈ xs, x.origin.sender = i.caller.id := by
  constructor
  · intro done
    obtain ⟨events,_,framed⟩ := rowInputs done
    exact ⟨events,fun x hit => (framed x hit).1⟩
  · rintro ⟨events,senders⟩
    refine rows.mpr ⟨recovered.mpr ⟨?_,?_,?_⟩,?_⟩
    · rw [List.map_map]
      exact events
    · rw [List.map_map]
      exact auth.stamps
    · intro a hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact ⟨senders _ mem,auth.framed _ mem⟩
    · rw [(CodeC10HostBuild.built.mp (accepted.mp pass).1).1]
      exact pass


def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output} {ss : List Trace} {bills : List Bill}
    {rules : Rules} {ms : List Reading} {prices : List Payment} {samples : List Sample},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit (record t samples) →
    Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t samples tr = some (xs,(((j,out),bills),prices)) →
    Origins files codes ctx hist states i enc w tr xs ∧
    CodeC10HostEffects.Certified profile chain r fuel j out.children (ms.map Reading.policy)
      samples xs ps s query (production fees) ∧
    CodeC10PriceReceipt.Certified (CodeC10PrincipalValue.context profile chain r.d.resolve)
      fuel j out.children ss bills ms prices (CodeC10GuestJournal.windows ps) ∧
    host prices = tr.host.gas ∧ cost tr.host.gas ss bills ≤ j.ctx.gas ∧
    (∃ marked, Added marked ss rules ∧ Passed profile env j out.children hints marked bills) ∧
    Passed profile env j out.children hints ss bills ∧
    (bills.map CodeC10ReturnTree.returns).sum ≤ CodeC10ReturnTree.total bills ∧
    CodeC10ReturnTree.total bills ≤ j.ctx.gas ∧
    Delivered profile env j out.children hints ∧
    Complete env j choices out ∧
    Closed files bundle table j out.children ps ∧
    CodeC10GuestQueue.Aligned CodeC10GuestJournal.Corresponds ps r.calls ∧
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query (production fees) ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Retained fuel j out.children ps r xs s query (production fees) call tr ∧
      Settled r xs ps s query (production fees) call tr ∧ ProtectedOutput r j a.ticket.key ∧
      CodeC10ArgumentOutput.Guarded profile chain j r a.ticket ∧
      CodeC10DeliveryOutput.Guarded profile chain j r a.ticket out.children ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Original profile chain e j r call a req ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs


theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10PriceReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices hints t xs tr out ss bills rules ms prices samples env r ps
    exactCatalog source valid initial prior aligned pass
  obtain ⟨done,paid⟩ := accepted.mp pass
  rw [← captured (pair := (j,out)) done] at source
  have base := cert exactCatalog source (CodeC10HostBuild.preparedInputs done) valid initial prior
    aligned paid
  obtain ⟨price,gas,bound,_,rest⟩ := base
  have closed := rest.2.2.2.2.2.2.1
  have effects := rest.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_,CodeC10HostEffects.certified closed done effects,price,gas,bound,rest⟩
  obtain ⟨_,_,_,_,_,_,_,rec,_,settled,_⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2
  exact origins rec settled

def Related (x y : List (Input n) × Priced) := x.1 = y.1 ∧ EquivalentPrice x.2 y.2

theorem mirrored (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    Mirrors Related
      (verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t samples tr)
      (verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t samples tr) := by
  rintro ⟨items,a⟩ ok
  obtain ⟨done,paid⟩ := accepted.mp ok
  obtain ⟨b,pass,eq⟩ := NativeC10PriceReceipt.mirrored
    (NativeC10ChildReceipt.mirrored safe parallel) _ paid
  rw [CodeC10HostBuild.isolated eq.1.1.1 eq.1.1.2.2] at done
  exact ⟨(items,b),accepted.mpr ⟨done,pass⟩,rfl,eq⟩

def view (fuel : Nat) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (a : List (Input n) × Priced) := showPrice fuel query fees s a.1 a.2

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t samples tr).map (view fuel query fees s) =
    (verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t samples tr).map (view fuel query fees s) := by
  refine CodeC10GuestPrivacy.project (mirrored safe parallel) (mirrored safe.symm parallel.symm) ?_
  rintro ⟨items,a⟩ ⟨ys,b⟩ ⟨same,equiv⟩
  change items = ys at same
  subst ys
  refine Prod.ext (Prod.ext ?_ equiv.1.2) equiv.2
  have eq := equiv.1.1
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs eq.1
  obtain ⟨program,result⟩ := CodeC10RollbackTree.isolated (fuel := fuel) eq.1 eq.2.2
  exact Prod.ext (Prod.ext done (Prod.ext calls eq.2.1))
    (Prod.ext program (result query (production fees) s _))

theorem rowsIsolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr).map (view fuel query fees s) =
    (fromRows profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr).map (view fuel query fees s) := by
  unfold fromRows
  cases recover i.caller.id es (tr.host.rows.map Effect.origin) with
  | none => rfl
  | some captured => exact isolated safe parallel

end SoraSwap.NativeC10HostReceipt

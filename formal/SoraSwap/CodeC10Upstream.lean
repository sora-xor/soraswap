/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Exposure

/-!
Discharge the opening-register premise of a signed capture using the earlier
activation, saved parameter table, router receipt or launchpad invocation.
Each case names its host coupling explicitly. The two computed helper
expressions are still interpreted at selection.
-/
namespace SoraSwap.CodeC10Upstream
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Events (Event Valid Admitted)
open CodeC10Coverage (Verified route)
open CodeC10Image (text)
open CodeC10Origin (start)
open CodeC10Helper (params pending)
open CodeC10Launch (Frame)
open CodeDelivery (Opening)
open CodeSelection (eval Algebra)
open CodeOrigin (term)
open CodeRecipes (profile)
open CodeC10TargetFlow (History)
open CodeC10Issue (registration issuance)
open CodeCatalog (Card)

variable {α : Type} {x : Loaded} {c : Card} {r : Frame α String}
  {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
  {src : String → String} {e : Event α String}

def Tracked (x : Loaded) (c : Card) (r : Frame α String) (src : String → String) :=
  ∃ found, ∀ j g, CodeC10Activation.Activation x c j found g →
    ∃ bank meaning, CodeC10Values.Run x.file (profile j found) (CodeC10Recipes.entry j)
      (start c) bank ∧ CodeC10Visible.Reads x j bank r.a r.view meaning ∧
      ∀ arg ∈ CodeDelivery.residual c, ∀ d,
        CodeC10Resolved.input j g arg = some d → meaning d = src arg.1

theorem tracked (ok : ∃ j, ∀ found, ∃ g, CodeC10Activation.Activation x c j found g)
    (read : Tracked x c r src) : Opening c r.a r.view src := by
  obtain ⟨j,all⟩ := ok
  obtain ⟨found,host⟩ := read
  obtain ⟨g,activation⟩ := all found
  obtain ⟨bank,meaning,path,words,named⟩ := host j g activation
  intro arg used
  obtain ⟨mem,other⟩ := List.mem_filter.mp used
  have known := (activation.checked.reached path).2
  obtain ⟨d,hit,value⟩ := CodeC10Visible.earlier activation.checked known words mem other
  exact value.trans (named arg used d hit)

/-- The host relates the table at the actual earlier call and the
post-capture register writes to this particular event's history. -/
def Saved (e : Event α String) (src : String → String) :=
  ∀ p, CodeC10Helper.Matches e.image e.card p →
    ∀ before stack tail, History (text e.image.file) (e.entry.address / 4) ⟨p.capture,stack⟩ before →
    e.prior = CodePassage.previous e.card.pc (CodeC10Entry.span e.card) ++
      (tail ++ (CodePassage.previous (p.capture + (p.slots+1)) (p.slots+1) ++ before)) →
    ∃ (a : Algebra α) (change : CodeC10Carry.Changes α),
      (∀ i name, (params e.card)[i]? = some name →
        e.machine.view (a.load (a.reg 10) (8*i)) = src name) ∧
      ∀ loaded, CodeC10Selection.run e.image.file a (CodeSelection.initial a)
        (CodeC10Carry.front p.capture p.slots) = some loaded →
        e.machine.a.reg = CodeC10Carry.replay (text e.image.file) change loaded tail

def Computations (c : Card) (r : Frame α String) (src : String → String) :=
  ∀ arg ∈ pending c, r.view (eval r.a (term arg.2)) = src arg.1

theorem saved (ok : Verified files bundle table) (valid : Valid files e)
    (kind : CodeC10Helper.helper e.card = true) (host : Saved e src)
    (expressions : Computations e.card e.machine src) :
    Opening e.card e.machine.a e.machine.view src := by
  obtain ⟨p,earlier,_,matched,cut,path,_⟩ := CodeC10Helper.atWrite ok.helpers valid.file
    valid.root valid.record kind valid.path
  obtain ⟨before,stack,tail,reached,prior,copy⟩ := CodeC10Helper.forwarded matched valid.root path
  rw [prior] at cut
  obtain ⟨a,change,args,reg⟩ := host p matched before stack tail reached cut
  obtain ⟨loaded,ran,kept⟩ := copy α a
  exact kept change String e.machine.view src args e.machine.a (reg _ ran) expressions

def Offering (x : Loaded) (c : Card) (r : Frame α String) (src : String → String) :=
  ∃ reg mint v, CodeC10Launch.Execution x reg mint v ∧
    v.arg 2 = src "sale_asset" ∧
    ((c = registration ∧ r = reg ∧ v.arg 1 = src "owning_domain") ∨
      (c = issuance ∧ r = mint ∧ v.arg 5 = src "initial_supply"))

theorem offering (ok : CodeC10Issue.Verified x) (run : Offering x c r src) :
    Opening c r.a r.view src := by
  obtain ⟨reg,mint,v,exec,sale,event⟩ := run
  obtain ⟨b,ps,reached,dst,prior⟩ := exec.path
  obtain ⟨_,a,pos,seen,same,domain,supply⟩ := CodeC10Issue.sameHistory ok reached
  have read := prior a pos
  have asset := (ok.register a (CodeC10Issue.forget seen)).1
  rcases event with ⟨rfl,rfl,owner⟩ | ⟨rfl,rfl,issued⟩
  · intro arg used
    change arg ∈ [("sale_asset",CodeCatalog.Place.reg 9),("owning_domain",.reg 23)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact (read.table _ _ asset).trans sale
    · exact (read.table _ _ domain).trans owner
  · intro arg used
    change arg ∈ [("sale_asset",CodeCatalog.Place.reg 9),("initial_supply",.reg 6)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact (dst.table _ _ (same.trans asset)).trans sale
    · exact (dst.table _ _ supply).trans issued

open CodeC10RouteEval (stage spec response expected)
open CodeRoutePrograms (side)

def Routed (x : Loaded) (c : Card) (r : Frame α String) (src : String → String) :=
  ∃ input answer depth m q direction limit receipt paid incoming, ∃ render : Nat → String,
    let base := decide (side m direction = 1)
    m ≠ CodeRouteTable.Method.direct ∧ c = route base incoming ∧
    stage x.file input answer depth m q direction limit = some receipt ∧
    response input answer false base q limit = some paid ∧
    r.view (r.a.reg 8) = render (input.field 0) ∧ render (input.field 0) = src "trader" ∧
    (if incoming then r.view (r.a.reg 24) = render q ∧ render q = src "amount_in"
     else r.view (r.a.reg 5) = render receipt.result ∧ render paid = src "amount_out")

theorem routed (ok : CodeC10RouteLink.Connected files table x) (run : Routed x c r src) :
    Opening c r.a r.view src := by
  obtain ⟨input,answer,depth,m,q,direction,limit,receipt,paid,incoming,render,
    indirect,site,ran,pool,who,name,value⟩ := run
  rw [CodeC10RouteLink.result ok, spec, decide_eq_false indirect] at ran
  split at ran
  · simp only [pool,Option.map_some,Option.some.injEq] at ran
    subst receipt c
    have trader := who.trans name
    intro arg used
    cases incoming
    · have output : r.view (r.a.reg 5) = src "amount_out" := value.1.trans value.2
      have rest : ∀ b, CodeDelivery.residual (route b false) =
          [("trader",CodeCatalog.Place.reg 8),("amount_out",.reg 5)] := by intro b; cases b <;> rfl
      rw [rest] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact trader
      · exact output
    · have deposit : r.view (r.a.reg 24) = src "amount_in" := value.1.trans value.2
      have rest : ∀ b, CodeDelivery.residual (route b true) =
          [("trader",CodeCatalog.Place.reg 8),("amount_in",.reg 24)] := by intro b; cases b <;> rfl
      rw [rest] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact trader
      · exact deposit
  · contradiction

/-- The concrete bundle decides which premise applies. The caller cannot
choose a different route for an otherwise unaccounted-for site. -/
structure Before (e : Event α String) (src : String → String) : Prop where
  active : e.card ∈ CodeC10Recipes.projected → Tracked e.image e.card e.machine src
  formal : CodeC10Helper.helper e.card = true → Saved e src ∧ Computations e.card e.machine src
  swap : e.card ∈ CodeC10Coverage.routes → Routed e.image e.card e.machine src
  supply : e.card ∈ CodeC10Coverage.supply → Offering e.image e.card e.machine src

theorem opening (ok : Verified files bundle table) (valid : Valid files e) (host : Before e src) :
    Opening e.card e.machine.a e.machine.view src := by
  rcases (CodeC10Events.site ok valid).1 with h | h | h | h
  · exact tracked h.2 (host.active h.1)
  · exact saved ok valid h.1 (host.formal h.1).1 (host.formal h.1).2
  · exact routed h.2 (host.swap h.1)
  · exact offering h.2 (host.supply h.1)

/-- Direct context, storage, and constant interpretations remain explicit. -/
structure Interpretation (e : Event α String) (src : String → String) : Prop where
  before : Before e src
  authority : e.machine.view e.machine.a.authority = src "context::authority()"
  subject : e.machine.view e.machine.a.subject = src "context::seiyaku_subject()"
  state : ∀ key k schema, CodeC10Origin.Scalar e.image.file key k schema →
    e.machine.view (eval e.machine.a (term (.state k schema))) = src key
  sale : e.card.op = .register → e.machine.view (e.machine.p.literal 69) = src "\"SALE\"" ∧
    e.machine.view (e.machine.p.number 29) = src "NumericSpec::fractional(28)" ∧
    e.machine.view (e.machine.p.number 1) = src "Mintable::Once"

theorem reads (ok : Verified files bundle table) (valid : Valid files e)
    (host : Interpretation e src) :
    CodeC10Recording.Reads e.image.file e.card e.machine src :=
  ⟨host.authority,host.subject,host.state,opening ok valid host.before,host.sale⟩

open CodeC10Exposure (Run)
open MultiSigner (journal)
open SourceAudit (fromModel)

variable {n : Nat}

/-- Relate the earlier inputs to each authorized journal position in
order. Only the ticket-local source reader can interpret a predicted field. -/
structure Capture (z : Run n α) : Prop where
  count : z.calls.length = (journal z.s z.xs).length
  host : ∀ before row after e, journal z.s z.xs = before ++ row :: after →
    z.calls[before.length]? = some e →
    ∀ l call r left right u v final a req,
      WriterReceipt.Receipt z.d z.s z.xs before row after l call r left right u v final a req →
      ∀ site b, (z.m.word a.ticket)[left.length]? = some site →
        AssetBinding.bind AssetBindings.all site = some b →
        e.card.name = AssetOperands.writer a.ticket.signature.root b.calls ∧
        e.card.ordinal = site.ordinal ∧
        ∃ source, Interpretation e source ∧
          ∃ f : SourceScope.Defaults n, ∀ pair ∈ b.write.args, ∀ value,
            CodeJournal.read (CodeScoped.isolate (fromModel z.d z.m z.ticks) a.ticket f)
              a.ticket left.length b pair.1 = some value → value.means z.d.resolve (source pair.2)

def Derives (files : List Loaded) :=
  ∀ {n : Nat} {α : Type} {z : Run n α}, Admitted files z.calls → Capture z →
    CodeC10Capture.Capture z.d z.m z.ticks z.s z.xs z.calls

theorem derives (ok : Verified files bundle table) : Derives files := by
  intro n α z valid capture
  refine ⟨capture.count,?_⟩
  intro before row after e split pos l call r left right u v final a req receipt site b step bind
  have good := valid e (List.mem_of_getElem? pos)
  obtain ⟨name,ordinal,src,host,fields⟩ := capture.host before row after e split pos l call r
    left right u v final a req receipt site b step bind
  exact ⟨name,ordinal,src,reads ok good host,fields⟩

end SoraSwap.CodeC10Upstream

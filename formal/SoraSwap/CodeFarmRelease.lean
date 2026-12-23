/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmOrigins
import SoraSwap.CodeFarmHistory
import SoraSwap.CodeFarmStorage

/-!
Replay a paid farm request with the invocation's actual ledger admission
function. The signed request determines the route and arguments. The
host supplies the execution slot on the restored ticket. The amount,
asset and direction are taken from the new compiled payment.

The posted checker matches an entry by name. We recover the unique
registry entry of that name. Equality of the entire recorded entry,
including its plan, requires membership in the checked registry.
-/
namespace SoraSwap.CodeFarmRelease
open FarmPosted (Manager Applied Ready At)
open FarmCalls (Snapshot Action)
open FarmJournal (Method Payment)
open CodeFarmClaim (Host Accurate)
open CodeFarmImage (Checked Bundle root)
open CodePolicy (Loaded)
open AssetAccess (Entry)
open AssetPermit (Approval)
open MultiSigner (Call Step Row events journal ledger)
open PostedHistory (Policy Batch batch)
open CanonicalRequest (Accepted signed)
open SignerTimeline (Population Event)
open BrowserSubmission (Delivery)
open CodeFarmOrigins (Source Protected)

def action : Method → CodeFarmBlocks.Action
  | .claim => .claim
  | .fund => .fund
  | .stake => .stake
  | .unstake => .unstake

variable {n : Nat} {images : List Loaded} {entries : List Entry} {image : Loaded}
  {g : Host} {d : Policy n} {c : Manager n} {s v start finish : Snapshot n}
  {x : Call n} {a : Approval n} {req : Accepted} {r : Method} {actor : Fin n}
  {i : Action} {q : Nat} {row : Row n} {p : Population}
  {xs l tail : List (Step p n)} {before after : List (Row n)}
  {u w t : Ledger.State n}

def Registered (entries : List Entry) (r : Method) (e : Entry) :=
  entries.filter (fun b => b.name == r.name) = [e] ∧
    e ∈ entries ∧ e.name = r.name ∧ e.mutable = true ∧ e.role = .assetOps

theorem registry (bundle : Bundle images entries) (r : Method) :
    ∃ e, Registered entries r e := by
  have selected : ((entries.filter fun b => b.name == r.name).map fun b => (b.mutable,b.role)) =
      [(true,.assetOps)] := by
    have role := bundle.roles (action r)
    cases r <;> exact role
  obtain ⟨e,only,matchRole⟩ := List.map_eq_singleton_iff.mp selected
  have hit : e ∈ entries.filter (fun b => b.name == r.name) := by rw [only]; simp
  obtain ⟨mem,name⟩ := List.mem_filter.mp hit
  exact ⟨e,only,mem,eq_of_beq name,Prod.mk.inj matchRole⟩

theorem Registered.unique {e other : Entry} (registered : Registered entries r e)
    (mem : other ∈ entries) (name : other.name = r.name) : other = e := by
  have found : other ∈ entries.filter (fun b => b.name == r.name) :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr name⟩
  rw [registered.1] at found
  exact List.mem_singleton.mp found

/-- Re-execute using only directory and resolution fields of the policy.
Approval, signature checks and registry checks are separate premises.
The posted operation, expected amount and post-state are outputs. -/
def replay (file : CodeImage.File) (g : Host) (d : Policy n) (c : Manager n)
    (s : Snapshot n) (grant : Ledger.Admit n) (k : Nat) (req : Accepted) :
    Option (Snapshot n × Payment n × Batch n) := do
  let (height,actor,r,i) ← CodeFarmSigned.restore d.users c d.resolve k req.val
  let (next,_) ← CodeFarmRuntime.report file g c.venue s ⟨height,actor,grant,i⟩
  let [y] := next.payments.drop s.payments.length | none
  guard (y.method = r ∧ y.caller = actor)
  let .send op ← CodeFarmPayment.move file c.venue y | none
  return (next,y,⟨r.name,some (k,req.val),[op]⟩)

theorem independent {other : Policy n} (same : d.users = other.users)
    (resolution : d.resolve = other.resolve) (file : CodeImage.File)
    (g : Host) (c : Manager n) (s : Snapshot n) (grant : Ledger.Admit n)
    (k : Nat) (req : Accepted) :
    replay file g d c s grant k req = replay file g other c s grant k req := by
  rw [replay,replay,same,resolution]

def reconstruct (file : CodeImage.File) (g : Host) (entries : List Entry) (d : Policy n)
    (c : Manager n) (s : Snapshot n) (grant : Ledger.Admit n) (k : Nat) (req : Accepted) :
    Option (Snapshot n × Payment n × Row n) := do
  let (next,y,b) ← replay file g d c s grant k req
  let [e] := entries.filter (fun e => e.name == b.name) | none
  guard (e.mutable = true ∧ e.role = .assetOps)
  let [op] := b.ops | none
  return (next,y,⟨some (k,req),e,op⟩)

structure Reproduced (image : Loaded) (g : Host) (entries : List Entry) (d : Policy n)
    (c : Manager n) (s : Snapshot n) (x : Call n) (v : Snapshot n) (a : Approval n)
    (req : Accepted) (r : Method) (actor : Fin n) (i : Action) (q : Nat) (row : Row n)
    (e : Entry) : Prop where
  imageChecked : Checked image
  declared : CodeImage.Complete image.file (root (action r))
  qualified : e.name = image.file.owner ++ "." ++ (root (action r)).method
  mask : (root (action r)).mask = 1
  executed : CodeFarmRuntime.execute image.file g c.venue s ⟨c.now a.ticket,actor,x.inv.auth,i⟩ =
    some (.accepted v (FarmRefinement.value c.venue s ⟨c.now a.ticket,actor,x.inv.auth,i⟩))
  transfer : CodeFarmPayment.move image.file c.venue ⟨r,actor,q,x.inv.auth⟩ = some (.send row.op)
  posted : replay image.file g d c s x.inv.auth a.ticket.key req =
    some (v,⟨r,actor,q,x.inv.auth⟩,batch x)
  recovered : reconstruct image.file g entries d c s x.inv.auth a.ticket.key req =
    some (v,⟨r,actor,q,x.inv.auth⟩,{row with entry := e})
  exactRow : row.entry ∈ entries →
    reconstruct image.file g entries d c s x.inv.auth a.ticket.key req =
      some (v,⟨r,actor,q,x.inv.auth⟩,row)
  frame : ∀ key, FarmTicket.position i ≠ some key →
    CodeFarmStorage.cells v g.stored key = CodeFarmStorage.cells s g.stored key

theorem reproduced {e : Entry} (ok : Checked image) (accurate : Accurate g c.venue)
    (registered : Registered entries r e)
    (receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req)
    (ready : Ready c s) (app : Applied d c s x v a r actor i q)
    (input : CodeFarmSigned.restore d.users c d.resolve a.ticket.key req.val =
      some (c.now a.ticket,actor,r,i)) :
    Reproduced image g entries d c s x v a req r actor i q row e := by
  let call : FarmCalls.Request n := ⟨c.now a.ticket,actor,x.inv.auth,i⟩
  have one : x.inv.ops = [row.op] := receipt.inside
  have op := (List.cons.inj (app.payment.symm.trans one)).1
  have ran := (FarmRefinement.applied ready app).1
  have executed : CodeFarmRuntime.execute image.file g c.venue s call =
      some (.accepted v (FarmRefinement.value c.venue s call)) :=
    (CodeFarmCommit.exactCall ok accurate s call).trans (congrArg some ran)
  have move : CodeFarmPayment.move image.file c.venue ⟨r,actor,q,x.inv.auth⟩ = some (.send row.op) := by
    simp [CodeFarmPayment.packet ok,Nat.ne_of_gt app.positive,app.distinct,op]
  have posted : replay image.file g d c s x.inv.auth a.ticket.key req =
      some (v,⟨r,actor,q,x.inv.auth⟩,batch x) := by
    unfold call at executed
    simp [replay,input,CodeFarmRuntime.report,executed,FarmProgram.report,
      app.journal,guard,move,batch,receipt.tag,app.entry,one]
  have name : row.entry.name = r.name := by rw [receipt.entry,app.entry]
  have recovered : reconstruct image.file g entries d c s x.inv.auth a.ticket.key req =
      some (v,⟨r,actor,q,x.inv.auth⟩,{row with entry := e}) := by
    simp [reconstruct,posted,batch,app.entry,registered.1,guard,registered.2.2.2.1,
      registered.2.2.2.2,one,receipt.identified]
  have qualified : e.name = image.file.owner ++ "." ++ (root (action r)).method := by
    rw [ok.registry,registered.2.2.1]
    cases r <;> rfl
  refine ⟨ok,ok.declared _,qualified,by cases r <;> rfl,executed,move,posted,recovered,?_,?_⟩
  · intro mem
    rw [recovered,← registered.unique mem name]
  · intro key untouched
    have keep := CodeFarmStorage.frame (v := c.venue) (s := s) (r := call)
      (a := g.stored) (b := g.stored) (key := key) untouched rfl
    unfold call FarmProgram.commit at keep
    rw [ran] at keep
    exact keep

structure Released (images : List Loaded) (g : Host) (entries : List Entry)
    (d : Policy n) (c : Manager n) (start finish : Snapshot n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n))
    (l : List (Step p n)) (x : Call n) (tail : List (Step p n))
    (a : Approval n) (req : Accepted) (s v : Snapshot n)
    (r : Method) (actor : Fin n) (i : Action) (q : Nat) (e : Entry)
    (j : Nat) (delivery : Delivery (p.context j)) : Prop where
  receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail [] []
    s.ledger v.ledger v.ledger a req
  secure : SharedSafety.Secure xs l tail v.ledger a.ticket.key req
  approval : Applied d c s x v a r actor i q
  prior : At c start s (ledger start.ledger l)
  post : At c start v v.ledger
  later : ∃ z, FarmPosted.clean z = finish ∧ FarmPosted.Follow d c v (FarmPosted.committed v.ledger tail) z
  registered : Registered entries r e
  label : row.entry.name = e.name
  grant : x.inv.auth s.ledger row.op = true
  settled : Ledger.step x.inv.auth s.ledger row.op = some v.ledger
  single : x.inv.ops = [row.op]
  paid : CodeFarmSigned.Paid c s v a.ticket actor q row.op r i
  covered : FarmPrecision.Covered c.venue c.origin v
  exactFields : CodeFarmSigned.Exact a.ticket r i
  account : d.resolve.account (d.users a.ticket.key).account = some actor
  named : CodeFarmSigned.Named c v finish actor i
  decoded : CodeFarmSigned.decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i)
  restored : CodeFarmSigned.restore d.users c d.resolve a.ticket.key req.val =
    some (c.now a.ticket,actor,r,i)
  time : s.farm.slot ≤ c.now a.ticket ∧ v.farm.slot = c.now a.ticket
  early : SharedSafety.Earliest l a.ticket.key req j delivery
  sent : Source (p := p) d c a req actor r i j delivery
  origins : CodeFarmSigned.Origins d.users c d.resolve xs a.ticket.key req actor r i
  available : ∀ cut, SharedObserver.Before (events xs) cut
    (.signature a.ticket.key (signed (p.sha a.ticket.key) req.val)) ↔
      ∃ k msg, Event.send k (.browser msg) ∈ (events xs).take cut ∧
        Source (p := p) d c a req actor r i k msg
  present : ∃ image ∈ images, Reproduced image g entries d c s x v a req r actor i q row e
  all : ∀ image ∈ images, image.file.owner = CodeFarmBlocks.owner →
    Reproduced image g entries d c s x v a req r actor i q row e
  output : ∀ codecs creds idle texts files,
    PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
    Protected xs a.ticket.key j delivery codecs creds texts files

theorem atRow (bundle : Bundle images entries) (accurate : Accurate g c.venue)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (FarmPosted.step d c) (FarmPosted.clean start)
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail a req s v r actor i q e j delivery,
      Released images g entries d c start finish xs before row after l x tail a req s v
        r actor i q e j delivery := by
  obtain ⟨l,x,tail,u,w,t,a,req,s,v,r,actor,i,q,receipt,secure,⟨j,delivery,early,_⟩,app,
    pre,post,later,fields,decoded,who,origins,read,restored,forward,height,named,paid⟩ :=
    CodeFarmSigned.atRow directory accepted codec initial scanned split
  obtain ⟨e,registered⟩ := registry bundle r
  obtain ⟨image,mem,checked⟩ := bundle.present
  have first : s.ledger = u := pre.2.2.trans (Option.some.inj receipt.first)
  have last : w = t := Option.some.inj receipt.last
  have exit := post.2.2
  subst u w t
  have source := CodeFarmOrigins.source (codec j) receipt app read early.1
  have name : row.entry.name = e.name := by rw [receipt.entry,app.entry,registered.2.2.1]
  have reproduce := fun {file : Loaded} (ok : Checked file) =>
    reproduced ok accurate registered receipt pre.1 app restored
  exact ⟨l,x,tail,a,req,s,v,r,actor,i,q,e,j,delivery,
    ⟨receipt,secure,app,pre,post,later,registered,name,receipt.grant,receipt.step,receipt.inside,
      paid,(FarmRefinement.applied pre.1 app).2,fields,who,named,decoded,restored,⟨forward,height⟩,
      early,source,origins,CodeFarmOrigins.available codec receipt secure app read,
      ⟨image,mem,reproduce checked⟩,fun f hit owner => reproduce (bundle.all f hit owner),
      fun _ _ _ _ _ pass => CodeFarmOrigins.protectedOutput receipt early source pass⟩⟩

end SoraSwap.CodeFarmRelease

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ByteAssets
import SoraSwap.CodeC10ControlPrivacy

/-! Compose strict byte control with the observer of ordered asset TLVs and
service frames. The equal-service premise is explicit. Operand preservation
and the choice of public control inputs remain obligations of the caller. -/
namespace SoraSwap.CodeC10ByteAudit
open AssetAccess (Entry Op)
open CodeC10Policy (Loaded)
open CodeC10Image (Root)
open CodeC10Dispatch (Table)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10ByteTrace (Trail state previous beginAt replay)
open CodeC10ControlPrivacy (Safe Agree record)
open CodeC10ByteAssets (Site Route Write)
open CodeC10Events (Event Valid Admitted observed service)
open CodeC10Coverage (Verified)
open CodePolicy (number)
open CodeCatalog (Card)

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x y : Loaded} {r u : Root} {a e : Entry} {t : Trail} {op : Op}
  {visible : Nat → Prop} {bs cs : List Bank} {α β γ : Type}

def event (x : Loaded) (r : Root) (t : Trail) (c : Card) (m : CodeC10Launch.Frame α β) :
    Event α β := ⟨x,c,r,(state x.file t).stack,previous x.file t,m⟩

def Evidence (files : List Loaded) (table : Table) (v : Event α β) :=
  ∃ t, Site v.image v.entry t (number v.card.op) ∧
    v.image ∈ files ∧ v.entry ∈ v.image.directory ∧
    Write files table v.image v.entry t v.card.op v.card ∧
    v.stack = (state v.image.file t).stack ∧ v.prior = previous v.image.file t ∧
    CodeDelivery.Preserves v.card v.machine.a v.machine.p v.machine.view

theorem valid {v : Event α β} (proof : Evidence files table v) : Valid files v := by
  obtain ⟨trail,site,mem,root,write,stack,prior,keep⟩ := proof
  obtain ⟨path,_,fetched,_⟩ := CodeC10ByteAssets.hit root site
  refine ⟨mem,write.card,root,?_,?_,keep⟩
  · rw [write.pc,stack,prior]
    exact path.history
  · rw [write.pc]
    exact fetched

theorem events (ok : Verified files bundle table) (mem : a ∈ bundle)
    (route : Route files bundle table (number op) t a x r e y u) :
    ∃ c, Write files table y u t op c ∧
      ∀ (α β : Type) (m : CodeC10Launch.Frame α β), CodeDelivery.Preserves c m.a m.p m.view →
        Evidence files table (event y u t c m) := by
  obtain ⟨_,_,_,place,site,_⟩ := CodeC10ByteAssets.chain ok mem route
  obtain ⟨c,write⟩ := CodeC10ByteAssets.writer ok place.loaded place.root site
  obtain rfl := write.operation
  exact ⟨c,write,fun _ _ _ keep => ⟨t,site,place.loaded,place.root,write,rfl,rfl,keep⟩⟩

theorem release (ok : Verified files bundle table) {xs : List (Event α β)} {ys : List (Event γ β)}
    (left : ∀ v ∈ xs, Evidence files table v) (right : ∀ v ∈ ys, Evidence files table v) :
    xs.map observed = ys.map observed ↔ xs.map service = ys.map service :=
  CodeC10Events.exact ok (fun _ h => valid (left _ h)) (fun _ h => valid (right _ h))

theorem hidden (ok : Verified files bundle table) (mem : x ∈ files) (root : r ∈ x.directory)
    (pass : replay x.file r bs = some t) (seen : fetchAt x.file t.frame.pc = some (.syscall (number op)))
    (clean : Safe x.file visible (beginAt x.file r) bs) (low : Agree visible bs cs) :
    record x.file (beginAt x.file r) bs = record x.file (beginAt x.file r) cs ∧
    replay x.file r cs = some t ∧ ∃ c, Write files table x r t op c := by
  obtain ⟨eq,replayed⟩ := CodeC10ControlPrivacy.privateInputs clean low
  exact ⟨eq,replayed.symm.trans pass,CodeC10ByteAssets.writer ok mem root ⟨⟨bs,pass⟩,seen⟩⟩

structure Checked (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  coverage : Verified files bundle table
  prefixes : ∀ x ∈ files, ∀ r ∈ x.directory, ∀ bs t, replay x.file r bs = some t →
    CodeC10ByteTrace.Path x.file r t (state x.file t) (previous x.file t) ∧
      (previous x.file t).length = bs.length
  direct : ∀ x ∈ files, ∀ r ∈ x.directory, ∀ t op, Site x r t (number op) →
    ∃ c, Write files table x r t op c
  dispatch : ∀ a ∈ bundle, ∀ x r t, CodeC10Chain.Location files a x r → Site x r t 0xa9 →
    ∃ cs, ((x.file,x.directory),cs) ∈ (CodeC10Dispatch.rows files).zip table ∧
      ∃ c ∈ cs, c.site.pc = (state x.file t).pc ∧
      CodeC10Dispatch.Resolved files a x r (state x.file t) (previous x.file t) c ∧
      ∀ d ∈ cs, d.site.pc = (state x.file t).pc → d = c
  permission : ∀ a ∈ bundle, ∀ op t x r e y u, Route files bundle table (number op) t a x r e y u →
    CodeTrace.Permission bundle a op ∧ CodeTrace.Permission bundle e op ∧
    CodeC10Delivery.Path files bundle table a x r e y u ∧ ∃ c, Write files table y u t op c
  immutable : ∀ a ∈ bundle, a.mutable = false → ∀ op t x r e y u,
    ¬ Route files bundle table (number op) t a x r e y u
  witnessed : ∀ a ∈ bundle, ∀ op t x r e y u, Route files bundle table (number op) t a x r e y u →
    ∃ c, Write files table y u t op c ∧
      ∀ (α β : Type) (m : CodeC10Launch.Frame α β), CodeDelivery.Preserves c m.a m.p m.view →
        Evidence files table (event y u t c m)
  control : ∀ x ∈ files, ∀ r ∈ x.directory, ∀ bs cs visible t op,
    replay x.file r bs = some t → fetchAt x.file t.frame.pc = some (.syscall (number op)) →
    Safe x.file visible (beginAt x.file r) bs → Agree visible bs cs →
    record x.file (beginAt x.file r) bs = record x.file (beginAt x.file r) cs ∧
    replay x.file r cs = some t ∧ ∃ c, Write files table x r t op c
  disclosure : ∀ (α β γ : Type) (xs : List (Event α β)) (ys : List (Event γ β)),
    (∀ v ∈ xs, Evidence files table v) → (∀ v ∈ ys, Evidence files table v) →
    (xs.map observed = ys.map observed ↔ xs.map service = ys.map service)

theorem checked (ok : Verified files bundle table) : Checked files bundle table := by
  exact ⟨ok,fun x _ _ root _ _ => CodeC10ByteTrace.reconstruct x.proof root,
    fun _ mem _ root _ _ => CodeC10ByteAssets.writer ok mem root,
    fun _ mem _ _ _ => CodeC10ByteAssets.nested ok mem,
    fun _ mem _ _ _ _ _ _ _ => CodeC10ByteAssets.authorized ok mem,
    fun _ mem view _ _ _ _ _ _ _ => CodeC10ByteAssets.readOnly ok mem view,
    fun _ mem _ _ _ _ _ _ _ => events ok mem,
    fun _ mem _ root _ _ _ _ _ => hidden ok mem root,
    fun _ _ _ _ _ => release ok⟩

end SoraSwap.CodeC10ByteAudit

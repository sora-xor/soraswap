/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedAccounting

/-! Bind each successful nonempty principal batch to one certified
external transaction. The native reader authenticates the input positions
and supplies the successful payloads and detached signatures. Selection
of the complete capture and the attribution of interior effects are
independent obligations. -/
namespace SoraSwap.KeyedJournal
open MultiSigner (Call Step Directory ledger events)
open KeyedAssets (Registry Checkpoint)
open KeyedReceipt (Pin Cut Receipt SameDelivery)
open EffectAudit (batches expected Permits)
open SignerTimeline (Population)
open SignerAudit (inputs)
open SignatureEncoding (encode)
open StateRoot (Bytes)
open Ledger (State)

structure Source where
  certified : Cut → Prop
  success : Cut → Nat → Bytes → Bytes → Prop

def Source.authority (src : Source) : KeyedReceipt.Authority :=
  ⟨src.certified, fun cut payload sig => ∃ i, src.success cut i payload sig⟩

structure Record where
  index : Nat
  payload : Bytes
  signature : Bytes

def Record.receipt (rec : Record) (cut : Cut) : Receipt :=
  ⟨cut,rec.payload,rec.signature⟩

def Authentic (src : Source) (cut : Cut) (rs : List Record) :=
  src.certified cut ∧ ∀ r ∈ rs, src.success cut r.index r.payload r.signature

variable {n : Nat} {pop : Population}

def linked (fields : SignerAudit.Decoders) (pin : Pin) (x : Call n) (rec : Record) : Bool :=
  match x.tag with
  | none => false
  | some (k,req) =>
    let f := fields k req.val.body
    decide (pin.network = req.val.network ∧
      f "transaction_payload_b64" = some (encode rec.payload) ∧
      f "signature_b64" = some (encode rec.signature))

def aligned (fields : SignerAudit.Decoders) (pin : Pin) : List (Call n) → List Record → Bool
  | [],[] => true
  | x::xs,r::rs => linked fields pin x r && aligned fields pin xs rs
  | _,_ => false

def check (fields : SignerAudit.Decoders) (pin : Pin) (cut : Cut)
    (bs : List (Call n)) (rs : List Record) :=
  decide (cut.pin = pin ∧ cut.global = true ∧ 2 ≤ pin.height ∧
    rs.Pairwise (fun x y => x.index < y.index) ∧ (rs.map Record.payload).Nodup) &&
  aligned fields pin bs rs

variable {src : Source} {pin : Pin} {cut : Cut} {rs : List Record}
  {users : Directory} {xs l r : List (Step pop n)} {x : Call n}
  {s t : State n} {allow : Permits n} {derive : CredentialBinding.Derive}
  {entries : List AssetAccess.Entry}

theorem positions {bs : List (Call n)} {fields : SignerAudit.Decoders}
    (ok : aligned fields pin bs rs = true) :
    bs.length = rs.length ∧ ∀ (i : Nat) y, bs[i]? = some y →
      ∃ rec, rs[i]? = some rec ∧ linked fields pin y rec = true := by
  induction bs generalizing rs with
  | nil =>
    cases rs <;> simp [aligned] at ok ⊢
  | cons head tail ih =>
    cases rs with
    | nil => simp [aligned] at ok
    | cons rec rest =>
      obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨size,atIndex⟩ := ih more
      refine ⟨by simp [size],?_⟩
      intro i y hit
      cases i with
      | zero =>
        have eq : head = y := Option.some.inj hit
        exact ⟨rec,rfl,eq ▸ one⟩
      | succ j => exact atIndex j y hit

def Posted (src : Source) (pin : Pin) (cut : Cut) (rs : List Record)
    (derive : CredentialBinding.Derive) (s : State n) (l : List (Step pop n))
    (x : Call n) (allow : Permits n) : Prop :=
  let i := (batches s (inputs l)).length
  ∃ rec k req d left right,
    rs[i]? = some rec ∧ src.success cut rec.index rec.payload rec.signature ∧
    x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
    events l = left ++ .send k (.browser d) :: right ∧ req.val = d.sent.req ∧
    SameDelivery src.authority pin d (rec.receipt cut) ∧
    CredentialBinding.Confirmed derive d.sent (encode rec.signature)

theorem posted (verified : EffectAudit.Verified entries users s xs allow)
    (keys : CredentialBinding.accept derive (events xs) = true)
    (native : Authentic src cut rs)
    (ok : check pop.fields pin cut (batches s (inputs xs)) rs = true)
    (split : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) : Posted src pin cut rs derive s l x allow := by
  have hit : (batches s (inputs xs))[(batches s (inputs l)).length]? = some x := by
    rw [split,EffectAudit.append,List.getElem?_append_right (by exact Nat.le_refl _)]
    change (batches (ledger s l) (.invoke x :: inputs r))[_]? = _
    simp [batches,ran,active]
  obtain ⟨pinned,align⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨chosen,scope,height,_,_⟩ := of_decide_eq_true pinned
  obtain ⟨rec,index,matchRec⟩ := (positions align).2 _ x hit
  have success := native.2 rec (List.mem_of_getElem? index)
  obtain ⟨k,q,tag,grant,origin,_⟩ := verified.origin l x r t split ran active
  obtain ⟨sig,d,before,after,seen,signature,request,bound,_⟩ := origin
  have sent : SignerTimeline.Event.send k (.browser d) ∈ events xs := by
    have mem : SignerTimeline.Event.send k (.browser d) ∈ events l :=
      seen.symm ▸ List.mem_append_right _ List.mem_cons_self
    rw [split]
    simp only [events,List.filterMap_append]
    exact List.mem_append_left _ mem
  simp only [linked,tag,decide_eq_true_eq] at matchRec
  obtain ⟨network,payload,inner⟩ := matchRec
  have same := Option.some.inj (signature.symm.trans inner)
  subst sig
  rw [request] at network payload inner
  have original := SignatureEncoding.encode_injective
    (Option.some.inj (payload.symm.trans bound.transaction))
  have localBytes : rec.payload = d.sent.exchange.localPayload := by
    rw [bound.evidence.matchPayload]
    change rec.payload = d.exchange.draft.payload
    rw [d.draft]
    exact original
  refine ⟨rec,k,q,d,before,after,index,success,tag,grant,seen,request,?_,
    CredentialBinding.browser keys sent bound⟩
  exact ⟨native.1,⟨chosen,scope,height⟩,network,
    ⟨rec.index,localBytes ▸ success⟩,original,payload,inner,bound⟩

/-- No signer secret, password, detached exchange or derivation
function is an input to the ordering check. The separate credential
check still needs the complete private history. -/
theorem independent {q : Population} {ys : List (Step q n)}
    (fields : pop.fields = q.fields) (observed : inputs xs = inputs ys) :
    check pop.fields pin cut (batches s (inputs xs)) rs =
      check q.fields pin cut (batches s (inputs ys)) rs := by
  rw [fields,observed]

variable {u v : KeyedWorld.World} {b : Checkpoint} {reg : Registry n}

/-- One independent chain selection for the ordered external successes
and both complete balance and definition table images. -/
theorem certified (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (ok : EffectAudit.accept users s xs allow = true) (backed : Ledger.Backed s)
    (keys : CredentialBinding.accept derive (events xs) = true)
    (native : Authentic src cut rs)
    (order : check pop.fields pin cut (batches s (inputs xs)) rs = true)
    (safe : KeyedAssets.Safe cut u v b)
    (checked : KeyedAssets.check cut reg b s (ledger s xs)
      (expected allow (batches s (inputs xs))) = true) :
    let bs := batches s (inputs xs)
    let js := expected allow bs
    src.certified cut ∧ cut.pin = pin ∧ cut.global = true ∧ 2 ≤ pin.height ∧
    bs.length = rs.length ∧ rs.Pairwise (fun a b => a.index < b.index) ∧
    (rs.map Record.payload).Nodup ∧
    EffectAudit.Verified entries users s xs allow ∧
    KeyedAssets.Verified reg b s (ledger s xs) js u v ∧
    (∀ e ∈ js, KeyedAccounting.Conserved reg b e.2.asset js) ∧
    ∀ l x r t, xs = l ++ .invoke x :: r →
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
      Posted src pin cut rs derive s l x allow := by
  obtain ⟨effects,state,conserved⟩ := KeyedAccounting.signed approved mapped ok backed safe checked
  obtain ⟨pinned,align⟩ := Bool.and_eq_true_iff.mp order
  obtain ⟨chosen,scope,height,ordered,distinct⟩ := of_decide_eq_true pinned
  exact ⟨native.1,chosen,scope,height,(positions align).1,ordered,distinct,
    effects,state,conserved,fun _ _ _ _ => posted effects keys native order⟩

end SoraSwap.KeyedJournal

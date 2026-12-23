/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsFinish

/-!
Bind an oracle event to the exact factory request, signer directory,
clock and configured ID resolution. These three Entry methods have no
principal effects and therefore need their own caller signatures.
The enclosing history checks signer evidence, the Entry grant and the
state-dependent publication guards.
-/
namespace SoraSwap.OptionsOracle

open AssetABI (Signature)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetValues (Values)
open MultiSigner (Directory)
open OptionsPosted (Manager PositionId SeriesId)
open Privacy (Bytes)

inductive Input (m p : Nat) where
  | mark (a : OptionsMark.Mark p)
  | publish (a : OptionsFinish.Final m)

inductive Route where
  | mark | shout | outperformance

def Route.method : Route → String
  | .mark => "publish_shout_mark"
  | .shout => "settle_shout_series"
  | .outperformance => "settle_outperformance_series"

def Route.signature (r : Route) : Signature :=
  ⟨"options.factory." ++ r.method,match r with
    | .mark => [⟨"position_id",.integer⟩,⟨"mark_price_bps",.integer⟩,
        ⟨"oracle_slot",.integer⟩,⟨"attestation_hash",.integer⟩]
    | .shout => [⟨"series_id",.integer⟩,⟨"final_mark_bps",.integer⟩,
        ⟨"oracle_slot",.integer⟩,⟨"attestation_hash",.integer⟩]
    | .outperformance => [⟨"series_id",.integer⟩,⟨"final_mark",.decimal⟩,
        ⟨"final_quote_mark",.decimal⟩,⟨"base_return_bps",.integer⟩,⟨"quote_return_bps",.integer⟩,
        ⟨"oracle_slot",.integer⟩,⟨"attestation_hash",.integer⟩]⟩

def signatures : List Signature :=
  [Route.mark.signature,Route.shout.signature,Route.outperformance.signature]

variable {n m p : Nat}

def Input.route : Input m p → Route
  | .mark _ => .mark
  | .publish a => match a.result with
    | .shout _ => .shout
    | .outperformance .. => .outperformance

def Input.method (a : Input m p) := a.route.method
def Input.signature (a : Input m p) := a.route.signature

def Input.now : Input m p → Nat
  | .mark a => a.now
  | .publish a => a.now

def Input.slot : Input m p → Int
  | .mark a => a.slot
  | .publish a => a.slot

def Input.hash : Input m p → Int
  | .mark a => a.hash
  | .publish a => a.hash

def Input.values (a : Input m p) (mgr : Manager n m p) : Values :=
  let stamp : Values := [("oracle_slot",.integer a.slot),("attestation_hash",.integer a.hash)]
  match a with
  | .mark x => ("position_id",.integer (mgr.positionId x.key)) ::
      ("mark_price_bps",.integer x.level) :: stamp
  | .publish x =>
    ("series_id",.integer (mgr.seriesId x.series)) :: match x.result with
    | .shout level => ("final_mark_bps",.integer level) :: stamp
    | .outperformance first quoteMark base quote =>
      ("final_mark",.decimal first) :: ("final_quote_mark",.decimal quoteMark) ::
      ("base_return_bps",.integer base) :: ("quote_return_bps",.integer quote) :: stamp

def resolved (mgr : Manager n m p) : Input m p → Bool
  | .mark a => decide (mgr.position (mgr.positionId a.key) = some a.key)
  | .publish a => decide (mgr.series (mgr.seriesId a.series) = some a.series)

def check (network : Bytes) (users : Directory) (resolve : Resolution n)
    (mgr : Manager n m p) (t : Ticket) (a : Input m p) : Bool :=
  t.check network users signatures && resolved mgr a &&
    decide (t.contract = "options.factory" ∧ t.method = a.method ∧ t.signature = a.signature ∧
      t.address = mgr.address ∧ resolve.account (users t.key).account = some mgr.oracle ∧
      mgr.now t = a.now ∧ AssetValues.decode t.args t.signature.params = some (a.values mgr))

structure Valid (network : Bytes) (users : Directory) (resolve : Resolution n)
    (mgr : Manager n m p) (t : Ticket) (a : Input m p) : Prop where
  ticket : AssetIntent.Valid network users signatures t
  identifier : resolved mgr a = true
  contract : t.contract = "options.factory"
  method : t.method = a.method
  signature : t.signature = a.signature
  address : t.address = mgr.address
  caller : resolve.account (users t.key).account = some mgr.oracle
  clock : mgr.now t = a.now
  args : AssetValues.decode t.args t.signature.params = some (a.values mgr)

variable {network : Bytes} {users : Directory} {resolve : Resolution n}
  {mgr : Manager n m p} {t : Ticket} {a b : Input m p} {field : String} {z : Int}

theorem checked : check network users resolve mgr t a = true ↔ Valid network users resolve mgr t a := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,AssetIntent.check_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ticket,id⟩,root,entry,sig,addr,who,time,args⟩
    exact ⟨ticket,id,root,entry,sig,addr,who,time,args⟩
  · rintro ⟨ticket,id,root,entry,sig,addr,who,time,args⟩
    exact ⟨⟨ticket,id⟩,root,entry,sig,addr,who,time,args⟩

theorem schemas : (signatures.map Signature.root).Nodup ∧
    ∀ s ∈ signatures, s.good = true := by
  have safe : signatures.all Signature.good = true := by decide +kernel
  exact ⟨by decide +kernel,List.all_eq_true.mp safe⟩

theorem Valid.authority (h : Valid network users resolve mgr t a) :
    (t.fields "authority").bind resolve.account = some mgr.oracle := by
  rw [h.ticket.authority,Option.bind_some,h.caller]

theorem Valid.target (h : Valid network users resolve mgr t a) :
    t.fields "contract_address" = some mgr.address ∧
    (users t.key).resolve mgr.address = some "options.factory" ∧
    t.fields "entrypoint" = some a.method ∧ t.root = a.signature.root := by
  exact ⟨by rw [h.ticket.address,h.address],by rw [← h.address,h.ticket.resolver,h.contract],
    by rw [h.ticket.entry,h.method],by rw [← h.signature,h.ticket.name]⟩

theorem Valid.payload (h : Valid network users resolve mgr t a) :
    AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm t.signature.keys ∧ (t.args.map Prod.fst).Nodup ∧
    (∀ k, (∃ v, (k,v) ∈ t.args) ↔ k ∈ t.signature.keys) ∧
    (t.fields "payload" = none ↔ t.signature.params = []) := by
  have good := schemas.2 _ h.ticket.declared
  rw [Signature.good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
  have keys : ∀ k ∈ t.signature.keys, ':' ∉ BodyCodec.quote k :=
    fun k hk => of_decide_eq_true (good.2 k hk)
  obtain ⟨order,raw⟩ := (AssetPayload.read_iff keys).mp h.ticket.read
  exact ⟨raw,order,AssetPayload.exact_fields good.1 keys h.ticket.read⟩

def Integer (t : Ticket) (field : String) (z : Int) :=
  t.args.lookup field = some z.repr ∧ AssetNumber.Fits z

def Decimal (t : Ticket) (field : String) (z : Int) :=
  t.args.lookup field = some (AssetNumber.render z) ∧
    ∃ mantissa scale, AssetNumber.parts (AssetNumber.render z) = some (mantissa,scale) ∧
      AssetNumber.Fits mantissa ∧ scale ≤ 28 ∧ z = mantissa * 10 ^ (28 - scale)

theorem Valid.integer (h : Valid network users resolve mgr t a)
    (seen : (field,.integer z) ∈ a.values mgr) : Integer t field z := by
  obtain ⟨text,read⟩ := (AssetValues.decoded h.args).2 _ seen
  obtain ⟨_,parsed,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  exact ⟨text,(AssetNumber.integer_exact.mp parsed).1⟩

theorem Valid.decimal (h : Valid network users resolve mgr t a)
    (seen : (field,.decimal z) ∈ a.values mgr) : Decimal t field z := by
  obtain ⟨text,read⟩ := (AssetValues.decoded h.args).2 _ seen
  obtain ⟨_,parsed,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  exact ⟨text,(AssetNumber.decimal_exact.mp parsed).1⟩

theorem Valid.slot (h : Valid network users resolve mgr t a) : Integer t "oracle_slot" a.slot := by
  apply h.integer
  cases a with
  | mark => simp [Input.values]
  | publish x => cases h : x.result <;> simp [Input.values,h]

theorem Valid.hash (h : Valid network users resolve mgr t a) : Integer t "attestation_hash" a.hash := by
  apply h.integer
  cases a with
  | mark => simp [Input.values]
  | publish x => cases h : x.result <;> simp [Input.values,h]

theorem Valid.mark {x : OptionsMark.Mark p} (h : Valid network users resolve mgr t (.mark x)) :
    PositionId mgr t x.key ∧ AssetNumber.Fits (mgr.positionId x.key) ∧
      Integer t "mark_price_bps" x.level := by
  have id := h.integer (field := "position_id") (z := mgr.positionId x.key) (.head _)
  exact ⟨⟨id.1,of_decide_eq_true h.identifier⟩,id.2,h.integer (.tail _ (.head _))⟩

theorem Valid.series {x : OptionsFinish.Final m} (h : Valid network users resolve mgr t (.publish x)) :
    SeriesId mgr t x.series ∧ AssetNumber.Fits (mgr.seriesId x.series) := by
  have id := h.integer (field := "series_id") (z := mgr.seriesId x.series) (.head _)
  exact ⟨⟨id.1,of_decide_eq_true h.identifier⟩,id.2⟩

theorem Valid.shout {x : OptionsFinish.Final m} {level : Int}
    (h : Valid network users resolve mgr t (.publish x)) (eq : x.result = .shout level) :
    Integer t "final_mark_bps" level := by
  exact h.integer (by simp [Input.values,eq])

theorem Valid.outperformance {x : OptionsFinish.Final m} {mark quoteMark base quote : Int}
    (h : Valid network users resolve mgr t (.publish x))
    (eq : x.result = .outperformance mark quoteMark base quote) :
    Decimal t "final_mark" mark ∧ Decimal t "final_quote_mark" quoteMark ∧
    Integer t "base_return_bps" base ∧ Integer t "quote_return_bps" quote := by
  refine ⟨h.decimal ?_,h.decimal ?_,h.integer ?_,h.integer ?_⟩ <;> simp [Input.values,eq]

theorem Valid.unique (h : Valid network users resolve mgr t a)
    (other : Valid network users resolve mgr t b) : a = b := by
  have values := Option.some.inj (h.args.symm.trans other.args)
  have clock := h.clock.symm.trans other.clock
  have first := h.identifier
  have last := other.identifier
  rcases a with ⟨⟨k,level,s,d,c⟩⟩ | ⟨⟨j,(⟨level⟩|⟨x,y,u,v⟩),s,d,c⟩⟩ <;>
    rcases b with ⟨⟨k',level',s',d',c'⟩⟩ | ⟨⟨j',(⟨level'⟩|⟨x',y',u',v'⟩),s',d',c'⟩⟩ <;>
    simp [Input.values,Input.slot,Input.hash] at values <;>
    simp only [resolved,decide_eq_true_eq,Input.now] at first last clock <;> grind

/-- At a fixed directory key and manager, the submitted request pins the
    entire event, including the position or series and publication time. -/
theorem Valid.request {u : Ticket} (h : Valid network users resolve mgr t a)
    (other : Valid network users resolve mgr u b) (key : t.key = u.key)
    (same : t.request = u.request) : t = u ∧ a = b := by
  have fields : t.fields = u.fields := by rw [Ticket.fields,same]; rfl
  have addr := h.address.trans other.address.symm
  have entry := Option.some.inj (h.ticket.entry.symm.trans (by rw [fields,other.ticket.entry]))
  have root := h.contract.trans other.contract.symm
  have sig := AssetABI.unique schemas.1 h.ticket.declared other.ticket.declared (by
    rw [h.ticket.name,other.ticket.name,Ticket.root,Ticket.root,root,entry])
  have args := Option.some.inj (h.ticket.read.symm.trans (by rw [sig,fields,other.ticket.read]))
  have eq : t = u := by cases t; cases u; simp_all only
  subst u
  exact ⟨rfl,h.unique other⟩

end SoraSwap.OptionsOracle

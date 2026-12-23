/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xExecution
import SoraSwap.AssetPermit
import SoraSwap.AssetSignatures

/-!
Check the ordered principal operations of all three n3x writers against
a quote computed independently from the request and a supplied snapshot.
The caller supplies faithful identifier resolution, context, hub configuration
and opening state, including scales and the reserve book. This check applies
to the three writer names. Other approvals pass through unchanged.
-/
namespace SoraSwap.N3xIntent

open AssetPermit (Approval Issued)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetABI (Signature)
open CanonicalRequest (Bytes Request)
open MultiSigner (Directory)
open N3xExecution.Projection

inductive Route
  | deposit | burn | claim
  deriving DecidableEq

def Route.name : Route → String
  | .deposit => "n3x.n3x_hub.deposit_and_mint"
  | .burn => "n3x.n3x_hub.burn_and_redeem"
  | .claim => "n3x.n3x_hub.claim_fees"

def Route.signature (r : Route) : Signature :=
  ⟨r.name, match r with
    | .deposit => [⟨"usdt_in",.quantity⟩,⟨"usdc_in",.quantity⟩,⟨"kusd_in",.quantity⟩]
    | .burn => [⟨"n3x_amount",.quantity⟩]
    | .claim => [⟨"recipient",.account⟩]⟩

def routes : List Route := [.burn,.claim,.deposit]

def route (name : String) := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "n3x.") =
      routes.map Route.signature := by
  decide +kernel

structure Snapshot (n : Nat) where
  cfg : Config n
  ctx : Context n
  state : Book

variable {n : Nat}

def quantity (t : Ticket) (key : String) := (t.args.lookup key).bind AssetNumber.quantity

def read (ρ : Resolution n) (t : Ticket) : Route → Option (Input n)
  | .deposit => do
    let x ← quantity t "usdt_in"
    let y ← quantity t "usdc_in"
    let z ← quantity t "kusd_in"
    return .deposit x y z
  | .burn => do return .burn (← quantity t "n3x_amount")
  | .claim => do
    let recipient ← t.args.lookup "recipient"
    return .claimFees (← ρ.account recipient)

def price (d : Snapshot n) (r : Route) (users : Directory) (ρ : Resolution n)
    (t : Ticket) : Option (Input n × Plan n) :=
  if t.signature = r.signature ∧ ρ.account (users t.key).account = some d.ctx.actor then do
    let i ← read ρ t r
    let p ← prepare d.cfg d.ctx d.state i
    return (i,p)
  else none

def review (network : Bytes) (users : Directory) (sigs : List Signature) (ρ : Resolution n)
    (venue : Ticket → Snapshot n) (a : Approval n) : Bool :=
  match route a.ticket.signature.root with
  | none => true
  | some r =>
    match price (venue a.ticket) r users ρ a.ticket, AssetPermit.compile network users sigs ρ a with
    | some (_,p), some ops => decide (p.ops = ops)
    | _,_ => false

/-- Recover each exact source spelling. Only the claim accepts a recipient. -/
def Fields (ρ : Resolution n) (t : Ticket) : Route → Input n → Prop
  | .deposit, .deposit x y z =>
    t.args.lookup "usdt_in" = some (AssetNumber.magnitude x) ∧
    t.args.lookup "usdc_in" = some (AssetNumber.magnitude y) ∧
    t.args.lookup "kusd_in" = some (AssetNumber.magnitude z)
  | .burn, .burn q => t.args.lookup "n3x_amount" = some (AssetNumber.magnitude q)
  | .claim, .claimFees a => ∃ name, t.args.lookup "recipient" = some name ∧ ρ.account name = some a
  | _, _ => False

structure Priced (d : Snapshot n) (r : Route) (users : Directory) (ρ : Resolution n)
    (t : Ticket) (i : Input n) (p : Plan n) : Prop where
  signature : t.signature = r.signature
  trader : ρ.account (users t.key).account = some d.ctx.actor
  fields : Fields ρ t r i
  prepared : prepare d.cfg d.ctx d.state i = some p

variable {network : Bytes} {users : Directory} {sigs : List Signature} {ρ : Resolution n}
  {venue : Ticket → Snapshot n} {a : Approval n} {book : List (Approval n)}
  {ops : List (Ledger.Op n)} {r : Route} {d : Snapshot n} {i : Input n} {p : Plan n}
  {t : Ticket} {k : Nat} {req : Request} {s z : Ledger.State n}

theorem spelling {key : String} {x : Nat} (ok : quantity t key = some x) :
    t.args.lookup key = some (AssetNumber.magnitude x) := by
  obtain ⟨raw,found,parsed⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parsed
  rwa [eq]

theorem fields (ok : read ρ t r = some i) : Fields ρ t r i := by
  cases r with
  | deposit =>
    obtain ⟨_,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,hz,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨spelling hx,spelling hy,spelling hz⟩
  | burn =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact spelling h
  | claim =>
    obtain ⟨name,found,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,resolved,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨name,found,resolved⟩

theorem priced (ok : price d r users ρ t = some (i,p)) : Priced d r users ρ t i p := by
  unfold price at ok
  split at ok
  · rename_i h
    obtain ⟨_,input,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,prepared,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨h.1,h.2,fields input,prepared⟩
  · contradiction

theorem Priced.payload (h : Priced d r users ρ t i p)
    (valid : AssetIntent.Valid network users sigs t) :
    (t.args.map Prod.fst).Perm r.signature.keys ∧
    AssetPayload.encode t.args = t.fields "payload" ∧
    (t.fields "authority").bind ρ.account = some d.ctx.actor := by
  have read := valid.read
  rw [h.signature] at read
  have keys : ∀ k ∈ r.signature.keys, ':' ∉ BodyCodec.quote k := by
    cases r <;> decide +kernel
  obtain ⟨perm,text⟩ := (AssetPayload.read_iff keys).mp read
  exact ⟨perm,text,by rw [valid.authority]; exact h.trader⟩

theorem checked (ok : book.all (review network users sigs ρ venue) = true)
    (issued : Issued network users sigs ρ book k req ops a)
    (name : a.ticket.signature.root = r.name) :
    ∃ i p, Priced (venue a.ticket) r users ρ a.ticket i p ∧ p.ops = ops := by
  have pass := List.all_eq_true.mp ok a issued.record.1
  have compiled := AssetPermit.compile_iff.mpr ⟨issued.valid,issued.issued⟩
  simp only [review,name,named,compiled] at pass
  cases h : price (venue a.ticket) r users ρ a.ticket with
  | none => simp [h] at pass
  | some pair =>
    obtain ⟨i,p⟩ := pair
    exact ⟨i,p,priced h,by simpa [h] using pass⟩

open N3xExecution (Invariant collected charge receipt)
open N3xLedger (send totalAt)

/-- Only deposits and burns change supply, even when IDs of basket
    legs coincide. A successful claim returns and clears all reserves. -/
def Outcome (d : Snapshot n) (p : Plan n) (s z : Ledger.State n) : Input n → Prop
  | .deposit x y w =>
    p = depositPlan d.cfg d.state d.ctx.actor x y w ∧
    p.result = some (minted d.cfg x y w) ∧ 0 < minted d.cfg x y w ∧
    ∀ coin, z.supply coin = s.supply coin +
      (if d.cfg.hub.token = coin then minted d.cfg x y w else 0)
  | .burn q =>
    p = burnPlan d.cfg d.state d.ctx.actor q ∧ 0 < q ∧ q ≤ d.state.basket.total ∧
    p.result = some (sum (amounts d.cfg d.state q)) ∧ 0 < sum (amounts d.cfg d.state q) ∧
    ∀ coin, z.supply coin + (if d.cfg.hub.token = coin then q else 0) = s.supply coin
  | .claimFees who =>
    p = claimPlan d.cfg.hub d.state who ∧ d.ctx.actor = d.cfg.owner ∧ who ≠ d.cfg.hub.vault ∧
    p.result = some (reserves d.state) ∧ 0 < reserves d.state ∧ reserves p.book = 0 ∧
    (∀ coin, z.supply coin = s.supply coin) ∧
    ∀ ctx recipient, execute d.cfg ctx p.book z (.claimFees recipient) = none
  | .tolerance _ => False

structure Settlement (d : Snapshot n) (i : Input n) (p : Plan n) (s z : Ledger.State n) : Prop where
  executed : execute d.cfg d.ctx d.state s i = some (p,z)
  authorized : d.ctx.assetOps ∧ d.ctx.initialized
  outcome : Outcome d p s z i
  balances : ∀ coin who, z.balance coin who + charge d.cfg d.ctx d.state coin who i =
    s.balance coin who + receipt d.cfg d.ctx d.state coin who i
  advances : ∀ paid, Invariant d.cfg d.state s paid →
    Invariant d.cfg p.book z (paid + collected i p)

private theorem neutral (coin : Ledger.Asset) (h : N3xLedger.Hub n) (src dst : Fin n)
    (x y w : Nat) :
    Accounting.sumFor coin Ledger.destroyed (send h src dst x y w) = 0 ∧
    Accounting.sumFor coin Ledger.issued (send h src dst x y w) = 0 := by
  have leg (asset amount : Nat) :
      Accounting.sumFor coin Ledger.destroyed (N3xLedger.move asset src dst amount) = 0 ∧
      Accounting.sumFor coin Ledger.issued (N3xLedger.move asset src dst amount) = 0 := by
    unfold N3xLedger.move
    split <;> simp [Accounting.sumFor,Ledger.issued,Ledger.destroyed]
  simp only [send,N3xLedger.append,(leg _ _).1,(leg _ _).2,Nat.add_zero,and_self]

theorem Priced.settled (h : Priced d r users ρ t i p)
    (ran : Ledger.run d.ctx.auth s p.ops = some z) : Settlement d i p s z := by
  have done := N3xExecution.executed.mpr ⟨h.prepared,ran⟩
  refine ⟨done,N3xExecution.authorized done,?_,N3xExecution.balances done,
    fun _ prior => N3xExecution.advances prior done⟩
  have supply (coin) := (Accounting.exact_batch coin d.ctx.actor ran).2
  cases i with
  | deposit x y w =>
    obtain ⟨⟨_,_,_,pos⟩,rfl,_⟩ := N3xExecution.deposit_iff.mp done
    refine ⟨rfl,rfl,pos,fun coin => ?_⟩
    have eq := supply coin
    simp only [depositPlan,N3xLedger.append,(neutral _ _ _ _ _ _ _).1,
      (neutral _ _ _ _ _ _ _).2] at eq
    simpa [Accounting.sumFor,Ledger.issued,Ledger.destroyed] using eq
  | burn q =>
    obtain ⟨⟨_,_,quote,pos⟩,rfl,_⟩ := N3xExecution.burn_iff.mp done
    obtain ⟨_,_,_,gt,le,_⟩ := N3xExecution.burn_quote.mp quote
    refine ⟨rfl,gt,le,rfl,pos,fun coin => ?_⟩
    have eq := supply coin
    simp only [burnPlan,N3xLedger.append,(neutral _ _ _ _ _ _ _).1,
      (neutral _ _ _ _ _ _ _).2] at eq
    simpa [Accounting.sumFor,Ledger.issued,Ledger.destroyed] using eq
  | claimFees who =>
    obtain ⟨⟨_,_,owner,sep,pos⟩,rfl,_⟩ := N3xExecution.claim_iff.mp done
    refine ⟨rfl,owner,sep,rfl,pos,rfl,fun coin => ?_,
      fun ctx recipient => (N3xExecution.no_replay done ctx recipient).2.2⟩
    simpa only [claimPlan,(neutral _ _ _ _ _ _ _).1,(neutral _ _ _ _ _ _ _).2,
      Nat.add_zero] using supply coin
  | tolerance _ =>
    have invalid := h.fields
    cases r <;> contradiction

theorem Settlement.loss (h : Settlement d i p s z) {coin : Ledger.Asset} {who : Fin n}
    (external : who ≠ d.cfg.hub.vault) (lost : z.balance coin who < s.balance coin who) :
    who = d.ctx.actor ∧
    ((∃ x y w, i = .deposit x y w ∧ 0 < totalAt d.cfg.hub coin x y w) ∨
      (∃ q, i = .burn q ∧ d.cfg.hub.token = coin ∧ 0 < q)) := by
  have eq : commit d.cfg d.ctx d.state s i = (p,z) := by rw [commit,h.executed]; rfl
  exact (N3xExecution.loss (c := d.cfg) (ctx := d.ctx) (s := d.state) (l := s)
    (k := i) (coin := coin) external (by rw [eq]; exact lost)).2.2

theorem committed (ok : book.all (review network users sigs ρ venue) = true)
    (issued : Issued network users sigs ρ book k req ops a)
    (name : a.ticket.signature.root = r.name)
    (ran : Ledger.run (venue a.ticket).ctx.auth s ops = some z) :
    ∃ i p, Priced (venue a.ticket) r users ρ a.ticket i p ∧ p.ops = ops ∧
      Settlement (venue a.ticket) i p s z := by
  obtain ⟨i,p,quoted,rfl⟩ := checked ok issued name
  exact ⟨i,p,quoted,rfl,quoted.settled ran⟩

theorem rollback (ok : book.all (review network users sigs ρ venue) = true)
    (issued : Issued network users sigs ρ book k req ops a)
    (name : a.ticket.signature.root = r.name)
    (failed : Ledger.run (venue a.ticket).ctx.auth s ops = none) :
    let d := venue a.ticket
    ∃ i p, Priced d r users ρ a.ticket i p ∧ p.ops = ops ∧
      commit d.cfg d.ctx d.state s i = (⟨d.state,[],none⟩,s) := by
  obtain ⟨i,p,quoted,rfl⟩ := checked ok issued name
  refine ⟨i,p,quoted,rfl,N3xExecution.failure ?_⟩
  simp [execute,quoted.prepared,failed]

end SoraSwap.N3xIntent

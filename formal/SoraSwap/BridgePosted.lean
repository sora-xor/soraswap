/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.BridgeCustody

/-!
Local ledger effects of a fixed bridge configuration. An interval
covers fee-paying listings or routed operations. An empty listing or
finalization notice ends the interval because it can change storage.
Global names, controls, complete local keys and immutable bindings come
from the authenticated host. Neither the remote facts accepted by the
proof authority nor any native SCCP route escrow are modeled here.
-/
namespace SoraSwap.BridgePosted
open Settlement (Registry Controls Call Run settle operation permitted record)
open BridgeCustody (Listing Book allocated Group Protected)
open BridgeCustody.Projection (register)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n : Nat) where
  address : String
  listing : Bool
  enabled : Bool
  treasury : Fin n
  coin : Ledger.Asset
  fee : Nat
  registry : Registry n
  controls : Controls n
  locals : List Nat
  identify : String → Option Nat
  name : Nat → String
  inverse : ∀ raw id, identify raw = some id → name id = raw
  assetOps : Ticket → Bool

structure State (n : Nat) where
  cash : Settlement.State n
  entries : Nat → Option (Listing n)

variable {n : Nat}

def State.ledger (s : State n) := s.cash.ledger
def State.book (s : State n) : Book n := ⟨s.ledger,s.entries⟩

inductive Route
  | finalize | lock | register
  deriving DecidableEq

def Route.name : Route → String
  | .finalize => "bridge.sccp_bridge.finalize_inbound"
  | .lock => "bridge.sccp_bridge.lock_to_remote"
  | .register => "bridge.sccp_bridge.register_bridge_asset"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .finalize => [⟨"route",.name⟩,⟨"message_id",.name⟩,⟨"recipient",.account⟩,⟨"amount",.quantity⟩]
    | .lock => [⟨"route",.name⟩,⟨"transfer",.name⟩,⟨"recipient",.name⟩,⟨"amount",.quantity⟩]
    | .register => [⟨"asset_key",.name⟩,⟨"asset",.asset⟩,⟨"home_domain",.integer⟩,⟨"decimals",.integer⟩]⟩

def routes : List Route := [.finalize,.lock,.register]

def route (name : String) := routes.find? fun r => decide (r.name = name)

def allowed (c : Manager n) (name : String) : Bool :=
  (route name).any fun r => (r == .register) == c.listing

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "bridge.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

inductive Action (n : Nat) where
  | register (key : Nat) (asset : Ledger.Asset) (home decimals : Int)
  | relay (e : Call n)

def identify (c : Manager n) (t : Ticket) (field : String) := (t.args.lookup field).bind c.identify
def account (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.account
def asset (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.asset
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def integer (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.integer

def read (c : Manager n) (ρ : Resolution n) (t : Ticket) (actor : Fin n) : Route → Option (Action n)
  | .register => do
    let key ← identify c t "asset_key"
    let coin ← asset ρ t "asset"
    let home ← integer t "home_domain"
    let decimals ← integer t "decimals"
    return .register key coin home decimals
  | .lock => do
    let path ← identify c t "route"
    let id ← identify c t "transfer"
    let target ← identify c t "recipient"
    let q ← quantity t "amount"
    return .relay ⟨path,id,q,.send actor target⟩
  | .finalize => do
    let path ← identify c t "route"
    let id ← identify c t "message_id"
    let target ← account ρ t "recipient"
    let q ← quantity t "amount"
    return .relay ⟨path,id,q,.receive actor target⟩

def Name (c : Manager n) (t : Ticket) (field : String) (id : Nat) : Prop :=
  t.args.lookup field = some (c.name id) ∧ c.identify (c.name id) = some id

def Fields (c : Manager n) (ρ : Resolution n) (t : Ticket) (actor : Fin n) : Route → Action n → Prop
  | .register,.register key coin home decimals =>
    Name c t "asset_key" key ∧ asset ρ t "asset" = some coin ∧
    t.args.lookup "home_domain" = some home.repr ∧ t.args.lookup "decimals" = some decimals.repr
  | .lock,.relay ⟨path,id,q,.send src target⟩ =>
    Name c t "route" path ∧ Name c t "transfer" id ∧ Name c t "recipient" target ∧
    t.args.lookup "amount" = some (AssetNumber.magnitude q) ∧ src = actor
  | .finalize,.relay ⟨path,id,q,.receive who target⟩ =>
    Name c t "route" path ∧ Name c t "message_id" id ∧ account ρ t "recipient" = some target ∧
    t.args.lookup "amount" = some (AssetNumber.magnitude q) ∧ who = actor
  | _,_ => False

variable {d : Policy n} {c : Manager n} {s v start z : State n} {e : Call n}
  {x : MultiSigner.Call n} {a : Approval n} {actor : Fin n} {i : Action n} {r : Route}
  {id path q dst : Nat} {recipient : Fin n} {t : Ticket} {out : Ledger.State n}
  {ρ : Resolution n} {field : String} {coin : Ledger.Asset} {home decimals : Int}

theorem identified (ok : identify c t field = some id) : Name c t field id := by
  obtain ⟨raw,h,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨by rwa [c.inverse raw id seen],by rwa [c.inverse raw id seen]⟩

theorem unambiguous {j : Nat} {u : Ticket} {other : String}
    (one : Name c t field id) (two : Name c u other j)
    (same : t.args.lookup field = u.args.lookup other) : id = j := by
  have eq := Option.some.inj (one.1.symm.trans (same.trans two.1))
  exact Option.some.inj (one.2.symm.trans (eq.symm ▸ two.2))

private theorem qty (ok : quantity t "amount" = some q) :
    t.args.lookup "amount" = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,raw⟩ := AssetNumber.quantity_exact parse
  rwa [raw]

private theorem num {value : Int} (ok : integer t field = some value) :
    t.args.lookup field = some value.repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp parse).2]

theorem fields (ok : read c ρ t actor r = some i) : Fields c ρ t actor r i := by
  cases r <;>
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp ok <;>
    obtain ⟨_,second,rest⟩ := Option.bind_eq_some_iff.mp rest <;>
    obtain ⟨_,third,rest⟩ := Option.bind_eq_some_iff.mp rest <;>
    obtain ⟨_,fourth,eq⟩ := Option.bind_eq_some_iff.mp rest <;> cases eq
  · exact ⟨identified first,identified second,third,qty fourth,rfl⟩
  · exact ⟨identified first,identified second,identified third,qty fourth,rfl⟩
  · exact ⟨identified first,second,num third,num fourth⟩

/-- Sum by asset and custody account, counting each local key once.
    Distinct routes need not have distinct keys or vaults. -/
def keys (c : Manager n) (coin : Ledger.Asset) (vault : Fin n) :=
  c.locals.filter fun k => decide (c.registry.homeDomain k = 0 ∧ c.registry.asset k = coin ∧
    c.registry.vault k = vault)

theorem group (unique : c.locals.Nodup) (coin : Ledger.Asset) (vault : Fin n) :
    Group c.registry coin vault (keys c coin vault) :=
  ⟨unique.filter _,fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩

/-- Only debit balances outside the protected groups on sends, including
    burns of a foreign representation that aliases a protected asset. -/
def permitted (c : Manager n) (e : Call n) : Prop :=
  let k := c.registry.key e.route
  (c.registry.homeDomain k = 0 → k ∈ c.locals) ∧
    match e.direction with
    | .send src _ => keys c (c.registry.asset k) src = []
    | .receive .. => True

instance (c : Manager n) (e : Call n) : Decidable (permitted c e) := by
  unfold permitted
  cases e.direction <;> dsimp only <;> infer_instance

def payment (c : Manager n) (s : State n) (actor : Fin n) : Action n → Option (Ledger.Op n)
  | .register key _ home decimals =>
    if c.listing = true ∧ c.enabled = true ∧ (s.entries key).isNone ∧
        home ≥ 0 ∧ decimals ≥ 0 ∧ decimals ≤ 28 ∧ actor ≠ c.treasury ∧ 0 < c.fee ∧
        keys c c.coin actor = [] then some ⟨c.coin,.transfer actor c.treasury c.fee⟩ else none
  | .relay e =>
    if c.listing = false ∧ Settlement.permitted c.registry c.controls s.cash e ∧ permitted c e then
      operation c.registry e
    else none

def write (c : Manager n) (s : State n) (actor : Fin n) (l : Ledger.State n) : Action n → State n
  | .register key coin home decimals =>
    ⟨{s.cash with ledger := l},
      fun j => if j = key then some ⟨coin,actor,home,decimals,c.fee⟩ else s.entries j⟩
  | .relay e => ⟨record c.registry s.cash e l,s.entries⟩

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read c d.resolve a.ticket actor r
  let op ← payment c s actor i
  if a.ticket.address = c.address ∧ c.assetOps a.ticket = true ∧ b.ops = [op] then
    let l ← Ledger.step (fun _ _ => true) s.ledger op
    return write c s actor l i
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

structure Applied (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n)
    (v : State n) (a : Approval n) (r : Route) (actor : Fin n) (i : Action n) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : c.assetOps a.ticket = true
  fields : Fields c d.resolve a.ticket actor r i
  posted : ∃ op, payment c s actor i = some op ∧ x.inv.ops = [op] ∧
    Ledger.step x.inv.auth s.ledger op = some v.ledger
  result : v = write c s actor v.ledger i

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨op,plan,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,ops⟩ := guards
    obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    change x.inv.ops = [op] at ops
    rw [ops] at ran
    have same : l = out := SwapPosted.same_run (auth := fun _ _ => true) (by simpa [Ledger.run] using paid) ran
    have actual : Ledger.step x.inv.auth s.ledger op = some l := by
      simpa [Ledger.run,← same] using ran
    have ledger : (write c s actor l i).ledger = l := by
      cases i with
      | register => rfl
      | relay e => obtain ⟨_,_,_,dir⟩ := e; cases dir <;> rfl
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨ledger.trans same,a,r,actor,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      fields input,⟨op,plan,ops,by rwa [ledger]⟩,by rw [ledger]⟩
  · contradiction

theorem Applied.registered (app : Applied d c s x v a r actor (.register id coin home decimals)) :
    c.listing = true ∧ actor ≠ c.treasury ∧ 0 < c.fee ∧ keys c c.coin actor = [] ∧
    x.inv.ops = [⟨c.coin,.transfer actor c.treasury c.fee⟩] ∧
    register x.inv.auth s.book c.enabled c.treasury actor c.coin c.fee id coin home decimals = some v.book ∧
    v.cash.locked = s.cash.locked := by
  obtain ⟨op,plan,ops,ran⟩ := app.posted
  simp only [payment] at plan
  split at plan
  · rename_i guards
    obtain ⟨phase,on,unused,valid,lo,hi,away,pos,free⟩ := guards
    cases plan
    refine ⟨phase,away,pos,free,ops,?_,by rw [app.result]; rfl⟩
    have checks : c.enabled ∧ (s.book.entries id).isNone ∧ home ≥ 0 ∧ decimals ≥ 0 ∧ decimals ≤ 28 :=
      ⟨on,unused,valid,lo,hi⟩
    simp only [register,guard,ite_eq_left checks,pure_bind,ite_eq_left (And.intro away pos)]
    change Ledger.step x.inv.auth s.book.ledger _ = _ at ran
    rw [ran]
    conv => rhs; rw [app.result]
    rfl
  · contradiction

theorem Applied.routed (app : Applied d c s x v a r actor (.relay e)) :
    c.listing = false ∧ permitted c e ∧ v.entries = s.entries ∧
    (∃ op, operation c.registry e = some op ∧ x.inv.ops = [op]) ∧
    settle c.registry c.controls x.inv.auth s.cash e = some v.cash := by
  obtain ⟨op,plan,ops,ran⟩ := app.posted
  simp only [payment] at plan
  split at plan
  · rename_i guards
    refine ⟨guards.1,guards.2.2,by rw [app.result]; rfl,⟨op,plan,ops⟩,?_⟩
    change Ledger.step x.inv.auth s.cash.ledger _ = _ at ran
    rw [settle,ite_eq_left guards.2.1,plan,Settlement.effect,ran]
    conv => rhs; rw [app.result]
    rfl
  · contradiction

theorem Applied.listed (app : Applied d c s x v a r actor (.register id coin home decimals)) :
    c.enabled = true ∧ s.entries id = none ∧ home ≥ 0 ∧ 0 ≤ decimals ∧ decimals ≤ 28 ∧
    v.entries id = some ⟨coin,actor,home,decimals,c.fee⟩ ∧
    v.ledger.balance c.coin actor + c.fee = s.ledger.balance c.coin actor ∧
    v.ledger.balance c.coin c.treasury = s.ledger.balance c.coin c.treasury + c.fee ∧
    v.ledger.supply = s.ledger.supply := by
  obtain ⟨_,away,_,_,_,ok,_⟩ := app.registered
  obtain ⟨on,unused,valid,lo,hi,saved,_⟩ := BridgeCustody.listed ok
  have fees := BridgeCustody.fee_paid ok
  simp only [ite_eq_right away] at fees
  exact ⟨on,unused,valid,lo,hi,saved,fees.1,fees.2.1,fees.2.2.2.2⟩

theorem Applied.locked
    (app : Applied d c s x v a r actor (.relay ⟨path,id,q,.send actor dst⟩)) :
    let k := c.registry.key path
    let asset := c.registry.asset k
    s.cash.outbound id = none ∧
    v.cash.outbound id = some ⟨path,actor,dst,q,s.cash.nextNonce path⟩ ∧
    v.cash.nextNonce path = s.cash.nextNonce path + 1 ∧
    v.ledger.balance asset actor + q = s.ledger.balance asset actor ∧
    if c.registry.homeDomain k = 0 then
      actor ≠ c.registry.vault k ∧ v.cash.locked k = s.cash.locked k + q ∧
      x.inv.ops = [⟨asset,.transfer actor (c.registry.vault k) q⟩] ∧
      v.ledger.supply asset = s.ledger.supply asset
    else x.inv.ops = [⟨asset,.burn actor q⟩] ∧ v.ledger.supply asset + q = s.ledger.supply asset := by
  obtain ⟨_,_,_,⟨_,op,ops⟩,ok⟩ := app.routed
  obtain ⟨fresh,away,stored,next⟩ := Settlement.outgoing_guard ok rfl
  obtain ⟨debited,flow⟩ := Settlement.outbound_exact ok rfl
  refine ⟨fresh,stored,next,debited,?_⟩
  dsimp only at flow ⊢
  split
  · rename_i localAsset
    simp only [operation,ite_eq_left localAsset,Option.some.injEq] at op
    have delta := Settlement.locked_delta ok (c.registry.key path)
    simp [Settlement.localFlow,Settlement.Call.outgoing,localAsset] at delta
    rw [ite_eq_left localAsset] at flow
    exact ⟨away localAsset,delta,by rw [ops,← op],flow.2⟩
  · rename_i foreign
    simp only [operation,ite_eq_right foreign,Option.some.injEq] at op
    rw [ite_eq_right foreign] at flow
    exact ⟨by rw [ops,← op],flow⟩

theorem Applied.finalized
    (app : Applied d c s x v a r actor (.relay ⟨path,id,q,.receive actor recipient⟩)) :
    let k := c.registry.key path
    let asset := c.registry.asset k
    actor = c.controls.proofAuthority ∧ s.cash.consumed id = false ∧ v.cash.consumed id = true ∧
    v.ledger.balance asset recipient = s.ledger.balance asset recipient + q ∧
    if c.registry.homeDomain k = 0 then
      recipient ≠ c.registry.vault k ∧ v.cash.locked k + q = s.cash.locked k ∧
      x.inv.ops = [⟨asset,.transfer (c.registry.vault k) recipient q⟩] ∧
      v.ledger.supply asset = s.ledger.supply asset
    else x.inv.ops = [⟨asset,.mint recipient q⟩] ∧ v.ledger.supply asset = s.ledger.supply asset + q := by
  obtain ⟨_,_,_,⟨_,op,ops⟩,ok⟩ := app.routed
  obtain ⟨authority,fresh,used,_⟩ := Settlement.incoming_guard ok rfl
  have flow := Settlement.inbound_exact ok rfl
  refine ⟨authority,fresh,used,?_⟩
  dsimp only at flow ⊢
  by_cases localAsset : c.registry.homeDomain (c.registry.key path) = 0
  · have away : recipient ≠ c.registry.vault (c.registry.key path) := by
      intro eq
      simp [operation,localAsset,eq] at op
    simp only [operation,ite_eq_left localAsset,ite_eq_right away,Option.some.injEq] at op
    rw [ite_eq_left localAsset,ite_eq_right away] at flow
    rw [ite_eq_left localAsset]
    have delta := Settlement.locked_delta ok (c.registry.key path)
    simp [Settlement.localFlow,Settlement.Call.outgoing,localAsset] at delta
    exact ⟨flow.2.1,away,delta,by rw [ops,← op],flow.2.2⟩
  · simp only [operation,ite_eq_right localAsset,Option.some.injEq] at op
    rw [ite_eq_right localAsset] at flow ⊢
    exact ⟨flow.1,by rw [ops,← op],flow.2⟩

/-- Every positive lock belongs to a local key in the supplied inventory. -/
def Tracked (c : Manager n) (s : State n) :=
  ∀ k, 0 < s.cash.locked k → k ∈ c.locals ∧ c.registry.homeDomain k = 0

def Covered (c : Manager n) (s : State n) :=
  ∀ coin vault, allocated (keys c coin vault) s.cash ≤ s.ledger.balance coin vault

def Ready (c : Manager n) (s : State n) :=
  Ledger.Backed s.ledger ∧ c.locals.Nodup ∧ Tracked c s ∧ Covered c s

def Surplus (c : Manager n) (s z : State n) :=
  ∀ coin vault, keys c coin vault ≠ [] →
    allocated (keys c coin vault) z.cash + s.ledger.balance coin vault ≤
      z.ledger.balance coin vault + allocated (keys c coin vault) s.cash

theorem protected_balance (permit : permitted c e)
    {vault : Fin n} (nonempty : keys c coin vault ≠ []) :
    Protected c.registry coin vault (keys c coin vault) e := by
  intro same
  constructor
  · intro localAsset here
    exact List.mem_filter.mpr ⟨permit.1 localAsset,decide_eq_true ⟨localAsset,same,here⟩⟩
  · intro sender dst direction eq
    have free := permit.2
    rw [direction,eq,same] at free
    exact nonempty free

theorem Applied.surplus (app : Applied d c s x v a r actor i) (initial : Ready c s) :
    Surplus c s v := by
  intro asset vault nonempty
  cases i with
  | register =>
    obtain ⟨_,_,_,free,_,ok,unchanged⟩ := app.registered
    have away (eq : asset = c.coin) : actor ≠ vault := by
      rintro rfl
      exact nonempty (eq.symm ▸ free)
    have bal := (BridgeCustody.listing_backed ok initial.1 asset away).2
    unfold allocated
    rw [unchanged,Nat.add_comm]
    exact Nat.add_le_add bal (Nat.le_refl _)
  | relay e =>
    obtain ⟨_,permit,_,_,ok⟩ := app.routed
    have run : Run c.registry s.cash [e] v.cash := .cons ok (.nil _)
    exact BridgeCustody.surplus run (group initial.2.1 _ _) (by
      intro call hit
      cases List.mem_singleton.mp hit
      exact protected_balance permit nonempty)

theorem Applied.preserved (app : Applied d c s x v a r actor i) (initial : Ready c s) :
    Ready c v := by
  obtain ⟨_,_,_,moved⟩ := app.posted
  refine ⟨Ledger.preserves moved initial.1,initial.2.1,?_,?_⟩
  · intro k pos
    cases i with
    | register =>
      rw [app.registered.2.2.2.2.2.2] at pos
      exact initial.2.2.1 k pos
    | relay e =>
      obtain ⟨_,permit,_,_,ok⟩ := app.routed
      by_cases active : k = c.registry.key e.route ∧ c.registry.homeDomain k = 0
      · obtain ⟨rfl,home⟩ := active
        exact ⟨permit.1 home,home⟩
      · have delta := Settlement.locked_delta ok k
        unfold Settlement.localFlow at delta
        rw [ite_eq_right (fun h => active ⟨h.1,h.2.1⟩),
          ite_eq_right (fun h => active ⟨h.1,h.2.1⟩)] at delta
        exact initial.2.2.1 k (by omega)
  · intro asset vault
    by_cases empty : keys c asset vault = []
    · simp [empty,allocated]
    have delta := app.surplus initial asset vault empty
    have covered := initial.2.2.2 asset vault
    omega

/-- Listing intervals retain prior entries. Routed intervals additionally
    recover a chronological execution under the original ledger grants. -/
structure History (c : Manager n) (s z : State n) : Prop where
  entries : ∀ k y, s.entries k = some y → z.entries k = some y
  flow : c.listing = false → ∃ calls, Run c.registry s.cash calls z.cash
  fees : c.listing = true → z.ledger.supply = s.ledger.supply ∧ z.cash.locked = s.cash.locked
  surplus : Surplus c s z

theorem History.refl (c : Manager n) (s : State n) : History c s s :=
  ⟨fun _ _ h => h,fun _ => ⟨[],.nil _⟩,fun _ => ⟨rfl,rfl⟩,
    fun _ _ _ => Nat.le_of_eq (Nat.add_comm ..)⟩

private theorem append {cfg : Registry n} {y u w : Settlement.State n}
    {calls : List (Call n)} {auth : Ledger.Admit n} {controls : Controls n}
    (prior : Run cfg y calls u) (ok : settle cfg controls auth u e = some w) :
    Run cfg y (calls ++ [e]) w := by
  induction prior with
  | nil => exact .cons ok (.nil _)
  | cons first _ ih => exact .cons first (ih ok)

theorem History.extend (prior : History c start s)
    (app : Applied d c s x v a r actor i) (initial : Ready c s) : History c start v := by
  have gain : Surplus c start v := by
    intro asset vault present
    have before := prior.surplus asset vault present
    have now := app.surplus initial asset vault present
    omega
  cases i with
  | register key asset home decimals =>
    obtain ⟨phase,_,_,_,_,ok,locks⟩ := app.registered
    obtain ⟨_,fresh,_,_,_,_,others,_⟩ := BridgeCustody.listed ok
    obtain ⟨supply,totals⟩ := prior.fees phase
    refine ⟨?_,by simp [phase],fun _ => ⟨(BridgeCustody.fee_paid ok).2.2.2.2.trans supply,
      locks.trans totals⟩,gain⟩
    intro k y hit
    have prev := prior.entries k y hit
    have away : k ≠ key := by rintro rfl; rw [show s.entries k = none from fresh] at prev; contradiction
    exact (others k away).trans prev
  | relay e =>
    obtain ⟨phase,_,same,_,ok⟩ := app.routed
    obtain ⟨calls,run⟩ := prior.flow phase
    exact ⟨by rw [same]; exact prior.entries,fun _ => ⟨calls ++ [e],append run ok⟩,by simp [phase],gain⟩

theorem History.accounting (hist : History c s z) (active : c.listing = false) (initial : Ready c s) :
    ∃ calls, Run c.registry s.cash calls z.cash ∧
      ∀ k asset,
        z.cash.locked k + (calls.map (Settlement.localFlow c.registry k false)).sum =
          s.cash.locked k + (calls.map (Settlement.localFlow c.registry k true)).sum ∧
        z.ledger.supply asset + (calls.map (Settlement.foreignFlow c.registry asset true)).sum =
          s.ledger.supply asset + (calls.map (Settlement.foreignFlow c.registry asset false)).sum := by
  obtain ⟨calls,run⟩ := hist.flow active
  exact ⟨calls,run,fun _ _ => (Settlement.conservation run initial.1 _ _).2⟩

theorem Applied.no_relist (app : Applied d c s x v a r actor (.register id coin home decimals))
    (later : History c v z) (auth : Ledger.Admit n) (who : Fin n)
    (other : Ledger.Asset) (h scale : Int) :
    register auth z.book c.enabled c.treasury who c.coin c.fee id other h scale = none := by
  have saved := later.entries id _ app.listed.2.2.2.2.2.1
  cases result : register auth z.book c.enabled c.treasury who c.coin c.fee id other h scale with
  | none => rfl
  | some _ =>
    have fresh : z.entries id = none := (BridgeCustody.listed result).2.1
    rw [fresh] at saved
    contradiction

theorem Applied.no_finalize
    (app : Applied d c s x v a r actor (.relay ⟨path,id,q,.receive actor recipient⟩))
    (later : History c v z) (controls : Controls n) (auth : Ledger.Admit n)
    (other amount : Nat) (who target : Fin n) :
    settle c.registry controls auth z.cash ⟨other,id,amount,.receive who target⟩ = none := by
  obtain ⟨phase,_,_,_,ok⟩ := app.routed
  obtain ⟨_,run⟩ := later.flow phase
  exact Settlement.no_repeat_inbound (f := ⟨other,id,amount,.receive who target⟩) ok rfl run rfl rfl controls auth

theorem Applied.no_lock
    (app : Applied d c s x v a r actor (.relay ⟨path,id,q,.send actor dst⟩))
    (later : History c v z) (controls : Controls n) (auth : Ledger.Admit n)
    (other amount target : Nat) (who : Fin n) :
    settle c.registry controls auth z.cash ⟨other,id,amount,.send who target⟩ = none ∧
    s.cash.nextNonce path < z.cash.nextNonce path := by
  obtain ⟨phase,_,_,_,ok⟩ := app.routed
  obtain ⟨_,run⟩ := later.flow phase
  have no := Settlement.outbound_unique (f := ⟨other,id,amount,.send who target⟩) ok rfl run rfl controls auth
  have next := Settlement.outbound_unique (f := ⟨path,id,amount,.send who target⟩) ok rfl run rfl controls auth
  exact ⟨no.1 rfl,next.2 rfl⟩

structure At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop where
  ready : Ready c s
  history : History c start s
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start : State n)
    (s v : State n) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨same,_,_,_,_,app⟩ := applied ran ok
  exact ⟨app.preserved prior.ready,prior.history.extend app prior.ready,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n) (start : State n)
    (xs : List (Step pop n)) (z : State n) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor i ∧ History c v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start) ⟨initial,.refl _ _,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨after.ready,.refl _ _,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.history⟩

end SoraSwap.BridgePosted

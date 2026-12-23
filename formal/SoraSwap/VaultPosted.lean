/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory
import SoraSwap.VaultJournal

/-!
Link the signed arguments, caller and exact payments of one registered
vault to the running share and redemption book. The fixed request names
are injective. The external occupancy test is the authenticated set of
names used by other vaults and stays fixed throughout this interval.
-/
namespace SoraSwap.VaultPosted
open Vault (Config State Event)
open VaultExecution (Call)
open VaultExecution.Projection (execute)
open VaultRelease (Later Valid)
open VaultJournal (postings)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n m : Nat) where
  address : String
  vault : String
  config : Config n
  name : Fin m → String
  unique : ∀ i j, name i = name j → i = j
  other : String → Bool
  now : Ticket → Nat

inductive Route
  | claim | deposit | request
  deriving DecidableEq

def Route.name : Route → String
  | .claim => "vaults.manager.claim_redeem"
  | .deposit => "vaults.manager.deposit"
  | .request => "vaults.manager.request_redeem"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .claim => [⟨"request_id",.name⟩]
    | .deposit => [⟨"vault_id",.name⟩,⟨"amount",.quantity⟩]
    | .request => [⟨"vault_id",.name⟩,⟨"request_id",.name⟩,⟨"shares",.quantity⟩]⟩

def routes : List Route := [.claim,.deposit,.request]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "vaults.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

variable {n m : Nat}

def identify (c : Manager n m) (t : Ticket) : Option (Fin m) := do
  let raw ← t.args.lookup "request_id"
  if c.other raw then none else (List.finRange m).find? (fun j => decide (c.name j = raw))

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def read (c : Manager n m) (t : Ticket) : Route → Option (Call m)
  | .claim => do return .claim (← identify c t)
  | .deposit => do
    if t.args.lookup "vault_id" = some c.vault then
      return .deposit (← quantity t "amount")
    else none
  | .request => do
    if t.args.lookup "vault_id" = some c.vault then
      return .request (← identify c t) (← quantity t "shares")
    else none

def step (d : Policy n) (c : Manager n m) (s : State n m) (b : Batch n) : Option (State n m) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read c a.ticket r
  let slot := c.now a.ticket
  if a.ticket.address = c.address ∧ s.slot ≤ slot then
    let (e,v) ← execute c.config (fun _ _ => true) {s with slot} actor i
    if b.ops = postings c.config e then some v else none
  else none

variable {d : Policy n} {c : Manager n m} {s v start z : State n m} {x : MultiSigner.Call n}
  {a : Approval n} {actor : Fin n} {e : Event n m} {i : Call m} {r : Route}
  {id : Fin m} {q : Nat} {t : Ticket} {out : Ledger.State n}

def Local (c : Manager n m) (t : Ticket) (id : Fin m) : Prop :=
  t.args.lookup "request_id" = some (c.name id) ∧ c.other (c.name id) = false

theorem local_id (ok : identify c t = some id) : Local c t id := by
  obtain ⟨raw,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · contradiction
  · rename_i free
    have hit := List.find?_some rest
    have eq := of_decide_eq_true hit
    exact ⟨by rw [eq,h],by simpa [eq] using free⟩

theorem unambiguous {j : Fin m} {u : Ticket}
    (one : Local c t id) (two : Local c u j)
    (same : t.args.lookup "request_id" = u.args.lookup "request_id") : id = j :=
  c.unique _ _ (Option.some.inj (one.1.symm.trans (same.trans two.1)))

def Fields (c : Manager n m) (t : Ticket) : Route → Call m → Prop
  | .deposit,.deposit q => t.args.lookup "vault_id" = some c.vault ∧
      t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .request,.request id q => t.args.lookup "vault_id" = some c.vault ∧ Local c t id ∧
      t.args.lookup "shares" = some (AssetNumber.magnitude q)
  | .claim,.claim id => Local c t id
  | _,_ => False

private theorem qty {field : String} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

theorem fields (ok : read c t r = some i) : Fields c t r i := by
  cases r with
  | claim =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact local_id h
  | deposit =>
    rw [read] at ok
    split at ok
    · rename_i name
      obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨name,qty h⟩
    · contradiction
  | request =>
    rw [read] at ok
    split at ok
    · rename_i name
      obtain ⟨_,key,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact ⟨name,local_id key,qty h⟩
    · contradiction

private theorem permission {auth : Ledger.Admit n} {op : Ledger.Op n} {l u : Ledger.State n}
    (paid : Ledger.step (fun _ _ => true) l op = some u)
    {ops : List (Ledger.Op n)} (ran : Ledger.run auth l (op :: ops) = some out) :
    Ledger.step auth l op = some u ∧ Ledger.run auth u ops = some out := by
  obtain ⟨y,h,rest⟩ := Option.bind_eq_some_iff.mp ran
  have grant := (Ledger.exact_step h).1
  unfold Ledger.step at h
  rw [grant] at h
  cases Option.some.inj (paid.symm.trans h)
  exact ⟨by unfold Ledger.step; rw [grant]; exact paid,rest⟩

theorem reauthorize {auth : Ledger.Admit n}
    (ok : execute c.config (fun _ _ => true) s actor i = some (e,v))
    (ran : Ledger.run auth s.ledger (postings c.config e) = some out) :
    v.ledger = out ∧ execute c.config auth s actor i = some (e,v) := by
  obtain ⟨record,move⟩ := VaultExecution.sound ok
  cases record with
  | deposit =>
    cases move with
    | deposit _ _ _ _ pos diff paid minted =>
      obtain ⟨one,rest⟩ := permission paid ran
      obtain ⟨two,done⟩ := permission minted rest
      exact ⟨Option.some.inj done,VaultExecution.complete (.deposit _) (.deposit _ _ _ _ _ pos diff one two)⟩
  | request =>
    cases move with
    | request _ _ _ _ fresh pos enough aligned burned =>
      obtain ⟨one,done⟩ := permission burned ran
      exact ⟨Option.some.inj done,VaultExecution.complete (.request _ _) (.request _ _ _ _ _ fresh pos enough aligned one)⟩
  | claim =>
    cases move with
    | claim _ _ req _ found owner due paid =>
      obtain ⟨one,done⟩ := permission paid ran
      exact ⟨Option.some.inj done,VaultExecution.complete (.claim _ _) (.claim _ _ _ req _ found owner due one)⟩

structure Applied (d : Policy n) (c : Manager n m) (s : State n m) (x : MultiSigner.Call n)
    (v : State n m) (a : Approval n) (r : Route) (actor : Fin n) (i : Call m) (e : Event n m) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  fields : Fields c a.ticket r i
  monotone : s.slot ≤ c.now a.ticket
  payments : x.inv.ops = postings c.config e
  executed : execute c.config x.inv.auth {s with slot := c.now a.ticket} actor i = some (e,v)

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i e, Applied d c s x v a r actor i e := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i valid
    obtain ⟨⟨e,u⟩,exec,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i matchOps
      cases rest
      have ops : x.inv.ops = postings c.config e := matchOps
      rw [ops] at ran
      obtain ⟨eq,result⟩ := reauthorize (c := c) exec ran
      obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
      unfold route at path
      have hit := List.find?_some path
      have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
      exact ⟨eq,a,r,actor,i,e,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
        by rw [issued.valid.address,valid.1],by rw [issued.valid.authority]; exact who,
        fields input,valid.2,ops,result⟩
    · contradiction
  · contradiction

/-- Each occupied slot in this book excludes use by another vault. -/
def Clean (c : Manager n m) (s : State n m) : Prop :=
  ∀ j, c.other (c.name j) = true → s.request j = none

theorem Applied.clean (app : Applied d c s x v a r actor i e) (prior : Clean c s) : Clean c v := by
  intro j occupied
  obtain ⟨record,move⟩ := VaultExecution.sound app.executed
  have args := app.fields
  cases record with
  | deposit => cases move; exact prior _ occupied
  | claim => cases move; exact prior _ occupied
  | request k q =>
    have free : c.other (c.name k) = false := by
      cases r <;> simp only [Fields] at args
      exact args.2.1.2
    have diff : j ≠ k := by intro eq; rw [eq,free] at occupied; contradiction
    have act := app.executed
    rw [execute] at act
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp act
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp [diff,prior _ occupied]

def Ready (c : Manager n m) (s : State n m) := Valid c.config s ∧ Clean c s

def At (c : Manager n m) (start s : State n m) (l : Ledger.State n) : Prop :=
  Later c.config start s ∧ Ready c s ∧ s.ledger = l

theorem advance (d : Policy n) (c : Manager n m) (start : State n m)
    (s v : State n m) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  obtain ⟨hist,⟨valid,clean⟩,rfl⟩ := prior
  obtain ⟨same,a,_,_,_,_,app⟩ := applied ran ok
  have tick := Vault.Step.advance (c := c.config) (auth := x.inv.auth) s _ app.monotone
  have move := (VaultExecution.sound app.executed).2
  exact ⟨(hist.next tick).next move,⟨(valid.step tick).step move,app.clean clean⟩,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n m) (start : State n m)
    (xs : List (Step pop n)) (z : State n m) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor i e, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor i e ∧ Later c.config v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n m}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨.refl _,initial,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨.refl _,after.2.1,after.2.2⟩ last
    rw [← before.2.2] at ran
    obtain ⟨_,a,route,actor,i,e,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,i,e,first,one,last,before,after,app,later.1⟩

theorem Applied.deposit (app : Applied d c s x v a r actor (.deposit q) e) :
    x.inv.ops = [⟨c.config.underlying,.transfer actor c.config.custody q⟩,
      ⟨c.config.share,.mint actor q⟩] ∧
    v.ledger.balance c.config.underlying actor + q = s.ledger.balance c.config.underlying actor ∧
    v.ledger.balance c.config.share actor = s.ledger.balance c.config.share actor + q ∧
    v.assets = s.assets + q ∧ v.shares = s.shares + q ∧ v.pending = s.pending := by
  obtain ⟨record,move⟩ := VaultExecution.sound app.executed
  cases record
  obtain ⟨_,_,loss,_,rest⟩ := Vault.deposit_exact move
  exact ⟨app.payments,loss,rest⟩

theorem Applied.request (app : Applied d c s x v a r actor (.request id q) e)
    (valid : Valid c.config s) (later : Later c.config v z) :
    s.request id = none ∧ c.other (c.name id) = false ∧
    x.inv.ops = [⟨c.config.share,.burn actor q⟩] ∧
    z.request id = some ⟨actor,q,c.now a.ticket + s.delay⟩ ∧
    v.ledger.balance c.config.share actor + q = s.ledger.balance c.config.share actor ∧
    v.assets + q = s.assets ∧ v.shares + q = s.shares ∧ v.pending = s.pending + q := by
  have args := app.fields
  have free : c.other (c.name id) = false := by
    cases r <;> simp only [Fields] at args
    exact args.2.1.2
  obtain ⟨record,move⟩ := VaultExecution.sound app.executed
  cases record
  have tick := valid.step (auth := x.inv.auth) (.advance s _ app.monotone)
  obtain ⟨fresh,_,_,saved,_,burn,_,rest⟩ := Vault.request_exact tick.sound move
  exact ⟨fresh,free,app.payments,(later.saved saved).1,burn,rest⟩

theorem Applied.claim (app : Applied d c s x v a r actor (.claim id) e)
    (valid : Valid c.config s) (later : Later c.config v z) :
    ∃ q due, s.request id = some ⟨actor,q,due⟩ ∧ due ≤ c.now a.ticket ∧
      x.inv.ops = [⟨c.config.underlying,.transfer c.config.custody actor q⟩] ∧
      v.pending + q = s.pending ∧ z.status id = .paid ∧
      (actor ≠ c.config.custody →
        v.ledger.balance c.config.underlying actor = s.ledger.balance c.config.underlying actor + q ∧
        v.ledger.balance c.config.underlying c.config.custody + q =
          s.ledger.balance c.config.underlying c.config.custody) ∧
      (actor = c.config.custody → v.ledger.balance c.config.underlying = s.ledger.balance c.config.underlying) := by
  have tick := valid.step (auth := x.inv.auth) (.advance s _ app.monotone)
  obtain ⟨q,due,found,mature,rfl,saved,paid,retired,rest⟩ := VaultRelease.receipt tick app.executed
  exact ⟨q,due,found,mature,app.payments,retired,(later.saved saved).2.1 paid,rest⟩

/-- Equality of the signed request names suffices, even with a new
    caller, permit, grant and height. -/
theorem Applied.no_replay {j : Fin m} {b : Approval n} {y : MultiSigner.Call n} {who : Fin n}
    {f : Event n m} {next : State n m} {d' : Policy n}
    (first : Applied d c s x v a .claim actor (.claim id) e)
    (valid : Valid c.config s) (later : Later c.config v z)
    (same : a.ticket.args.lookup "request_id" = b.ticket.args.lookup "request_id") :
    ¬ Applied d' c z y next b .claim who (.claim j) f := by
  intro again
  have eq := unambiguous (c := c) (id := id) (j := j) first.fields again.fields same
  subst j
  have tick := valid.step (auth := x.inv.auth) (.advance s _ first.monotone)
  have tail := later.next (auth := y.inv.auth) (.advance z _ again.monotone)
  have refusal := VaultRelease.no_replay tick first.executed tail y.inv.auth who
  rw [again.executed] at refusal
  contradiction

/-- The signed name links a later payout to its burn, including the
    caller, amount and original deadline, even if host grants change. -/
theorem Applied.redemption {j : Fin m} {b : Approval n} {y : MultiSigner.Call n} {who : Fin n}
    {f : Event n m} {next : State n m} {d' : Policy n}
    (burn : Applied d c s x v a .request actor (.request id q) e)
    (valid : Valid c.config s) (later : Later c.config v z)
    (same : a.ticket.args.lookup "request_id" = b.ticket.args.lookup "request_id")
    (payout : Applied d' c z y next b .claim who (.claim j) f) :
    who = actor ∧ c.now a.ticket + s.delay ≤ c.now b.ticket ∧
    x.inv.ops = [⟨c.config.share,.burn actor q⟩] ∧
    y.inv.ops = [⟨c.config.underlying,.transfer c.config.custody actor q⟩] ∧
    next.pending + q = z.pending ∧ next.status id = .paid := by
  have eq := unambiguous (c := c) (id := id) (j := j) burn.fields.2.1 payout.fields same
  subst j
  obtain ⟨_,_,debited,saved,_⟩ := burn.request valid later
  have tick := valid.step (auth := x.inv.auth) (.advance s _ burn.monotone)
  have current := (tick.step (VaultExecution.sound burn.executed).2).later later
  obtain ⟨_,_,found,due,ops,delta,paid,_⟩ := payout.claim current (.refl _)
  cases Option.some.inj (saved.symm.trans found)
  exact ⟨rfl,due,debited,ops,delta,paid⟩

theorem Applied.no_reissue {j : Fin m} {b : Approval n} {y : MultiSigner.Call n} {who : Fin n}
    {f : Event n m} {next : State n m} {d' : Policy n} {amount : Nat}
    (first : Applied d c s x v a .request actor (.request id q) e)
    (valid : Valid c.config s) (later : Later c.config v z)
    (same : a.ticket.args.lookup "request_id" = b.ticket.args.lookup "request_id") :
    ¬ Applied d' c z y next b .request who (.request j amount) f := by
  intro second
  have eq := unambiguous (c := c) (id := id) (j := j) first.fields.2.1 second.fields.2.1 same
  subst j
  obtain ⟨_,_,_,saved,_⟩ := first.request valid later
  have tick := valid.step (auth := x.inv.auth) (.advance s _ first.monotone)
  have current := (tick.step (VaultExecution.sound first.executed).2).later later
  have fresh := (second.request current (.refl _)).1
  rw [saved] at fresh
  contradiction

end SoraSwap.VaultPosted

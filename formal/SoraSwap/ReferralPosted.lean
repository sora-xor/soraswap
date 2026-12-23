/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.ReferralExecution

/-!
One referral registry between member binding changes. Reconstruct every
payment using the supplied stable member directory, opening liabilities
and the same ordered approval records as native replay.
-/
namespace SoraSwap.ReferralPosted
open ReferralExecution (Config Registry Call History Sound Fixed execute)
open AssetPermit (Approval)
open AssetIntent (Ticket)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n m : Nat) where
  address : String
  config : Config n
  base : Nat
  identify : String → Option (Fin m)
  name : Fin m → String
  inverse : ∀ raw j, identify raw = some j → name j = raw
  definitionFound : Ticket → Bool

inductive Route
  | accrue | claim
  deriving DecidableEq

def Route.name : Route → String
  | .accrue => "referral.registry.accrue"
  | .claim => "referral.registry.claim"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .accrue => [⟨"member",.name⟩,⟨"amount",.quantity⟩]
    | .claim => [⟨"member",.name⟩]⟩

def routes : List Route := [.accrue,.claim]

def route (name : String) := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "referral.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

variable {n m : Nat} {d : Policy n} {c : Manager n m} {s v u start z : Registry n m}
  {x : MultiSigner.Call n} {a : Approval n} {t : Ticket} {r : Route}
  {actor : Fin n} {j : Fin m} {i : Call m} {q : Nat}

def identify (c : Manager n m) (t : Ticket) := (t.args.lookup "member").bind c.identify
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def read (c : Manager n m) (t : Ticket) : Route → Option (Fin m × Call m)
  | .accrue => do return (← identify c t,.accrue (← quantity t "amount") (c.definitionFound t))
  | .claim => do return (← identify c t,.claim)

def Fields (c : Manager n m) (t : Ticket) (j : Fin m) (r : Route) (i : Call m) : Prop :=
  t.args.lookup "member" = some (c.name j) ∧ c.identify (c.name j) = some j ∧
    match r,i with
    | .accrue,.accrue q found =>
      t.args.lookup "amount" = some (AssetNumber.magnitude q) ∧ found = c.definitionFound t
    | .claim,.claim => True
    | _,_ => False

theorem fields (ok : read c t r = some (j,i)) : Fields c t j r i := by
  cases r with
  | accrue =>
    obtain ⟨k,id,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,amt,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,seen,hit⟩ := Option.bind_eq_some_iff.mp id
    obtain ⟨_,value,parse⟩ := Option.bind_eq_some_iff.mp amt
    obtain ⟨_,_,_,_,_,_,raw⟩ := AssetNumber.quantity_exact parse
    refine ⟨?_,?_,?_,rfl⟩
    · rwa [c.inverse _ _ hit]
    · rwa [c.inverse _ _ hit]
    · rwa [raw]
  | claim =>
    obtain ⟨k,id,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,seen,hit⟩ := Option.bind_eq_some_iff.mp id
    exact ⟨by rwa [c.inverse _ _ hit],by rwa [c.inverse _ _ hit],trivial⟩

def transfer (c : Config n) (s : Registry n m) (j : Fin m) (actor : Fin n) : Call m → Option (Ledger.Op n)
  | .accrue q _ => some ⟨c.asset,.transfer actor c.treasury q⟩
  | .claim => some ⟨c.asset,.transfer c.treasury actor (s.book j).pending⟩
  | .bind _ => none

def step (d : Policy n) (c : Manager n m) (s : Registry n m) (b : Batch n) : Option (Registry n m) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let (j,i) ← read c a.ticket r
  let op ← transfer c.config s j actor i
  if a.ticket.address = c.address ∧ b.ops = [op] then
    execute c.config (fun _ _ => true) s j actor i
  else none

theorem scope {approvals : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree approvals users other) (network : CanonicalRequest.Bytes)
    (ρ : AssetInstruction.Resolution n) (c : Manager n m) :
    step ⟨network,users,ρ,approvals⟩ c = step ⟨network,other,ρ,approvals⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,approvals⟩ b with
  | none => rfl
  | some a =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same a issued.record.1).1]

private theorem reauthorize {auth : Ledger.Admit n} {o : Ledger.Op n} {l : Ledger.State n}
    (line : transfer c.config s j actor i = some o)
    (ran : Ledger.run auth s.ledger [o] = some l)
    (ok : execute c.config (fun _ _ => true) s j actor i = some v) :
    v.ledger = l ∧ execute c.config auth s j actor i = some v := by
  obtain ⟨_,moved,done⟩ := Option.bind_eq_some_iff.mp ran
  have eq : Ledger.step auth s.ledger o = Ledger.step (fun _ _ => true) s.ledger o := by
    unfold Ledger.step
    rw [(Ledger.exact_step moved).1]
  have payment : Ledger.step (fun _ _ => true) s.ledger o = some v.ledger := by
    cases i with
    | bind => contradiction
    | claim => cases line; exact (ReferralExecution.claimed ok).2.2.2.2.1
    | accrue => cases line; exact (ReferralExecution.accrued ok).2.2.2.2.2.1
  rw [eq,payment] at moved
  cases moved
  refine ⟨Option.some.inj done,?_⟩
  cases i with
  | bind => contradiction
  | claim | accrue => cases line; simp only [execute,eq] at ok ⊢; exact ok

structure Applied (d : Policy n) (c : Manager n m) (s : Registry n m) (x : MultiSigner.Call n)
    (v : Registry n m) (a : Approval n) (r : Route) (actor : Fin n) (j : Fin m) (i : Call m) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  fields : Fields c a.ticket j r i
  payment : ∃ o, transfer c.config s j actor i = some o ∧ x.inv.ops = [o]
  executed : execute c.config x.inv.auth s j actor i = some v

theorem applied {out : Ledger.State n} (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor j i, Applied d c s x v a r actor j i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨j,i⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨o,line,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i valid
    have ops : x.inv.ops = [o] := valid.2
    rw [ops] at ran
    obtain ⟨eq,exec⟩ := reauthorize (c := c) line ran rest
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨eq,a,r,actor,j,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,valid.1],by rw [issued.valid.authority]; exact who,
      fields input,⟨o,line,ops⟩,exec⟩
  · contradiction

def Ready (c : Manager n m) (s : Registry n m) : Prop :=
  ReferralExecution.valid c.config ∧ Sound c.config c.base s

def At (c : Manager n m) (start s : Registry n m) (l : Ledger.State n) : Prop :=
  History c.config start s ∧ Ready c s ∧ Fixed start.book s.book ∧
  s.ledger.supply = start.ledger.supply ∧ s.ledger = l

theorem advance (d : Policy n) (c : Manager n m) (start : Registry n m)
    (s v : Registry n m) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  obtain ⟨hist,⟨cfg,safe⟩,fixed,supply,rfl⟩ := prior
  obtain ⟨same,_,_,actor,j,i,app⟩ := applied ran ok
  have next := hist.next x.inv.auth j actor i
  simp only [ReferralExecution.applyCall,app.executed,Option.getD_some] at next
  obtain ⟨good,stable,eq⟩ := ReferralExecution.preserves cfg safe app.executed
  exact ⟨next,⟨cfg,good⟩,fixed.trans stable,eq.trans supply,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n m) (start : Registry n m)
    (xs : List (Step pop n)) (z : Registry n m) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor j i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor j i ∧ History c.config v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : Registry n m}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨.start,initial,fun _ _ => ⟨rfl,rfl⟩,rfl,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨.start,after.2.1,fun _ _ => ⟨rfl,rfl⟩,rfl,after.2.2.2.2⟩ last
    rw [← before.2.2.2.2] at ran
    obtain ⟨_,a,route,actor,j,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,j,i,first,one,last,before,after,app,later.1⟩

theorem Applied.funding {found : Bool} (app : Applied d c s x v a .accrue actor j (.accrue q found))
    (ready : Ready c s) :
    c.definitionFound a.ticket = true ∧ 0 < q ∧ c.config.tick ∣ q ∧
    x.inv.ops = [⟨c.config.asset,.transfer actor c.config.treasury q⟩] ∧
    (match (s.book j).parent with
    | none => (v.book j).pending = (s.book j).pending + q ∧
        ∀ k, k ≠ j → v.book k = s.book k
    | some p =>
      let portion := ReferralExecution.split c.config q
      j ≠ p ∧ (v.book j).pending = (s.book j).pending + portion ∧
      (v.book p).pending = (s.book p).pending + (q - portion) ∧
      portion * 10000 ≤ q * c.config.direct ∧ q * c.config.direct < (portion + c.config.tick) * 10000 ∧
      ∀ k, k ≠ j → k ≠ p → v.book k = s.book k) := by
  obtain ⟨_,pos,yes,aligned,_,_,update⟩ := ReferralExecution.accrued app.executed
  obtain ⟨o,line,ops⟩ := app.payment
  cases line
  refine ⟨app.fields.2.2.2.symm.trans yes,pos,aligned,ops,?_⟩
  rw [update]
  cases parent : (s.book j).parent with
  | none => exact ReferralExecution.solo parent
  | some p => exact ReferralExecution.divided ready.1 ready.2.rows parent

theorem Applied.payout (app : Applied d c s x v a .claim actor j .claim) :
    (s.book j).owner = some actor ∧ 0 < (s.book j).pending ∧ c.config.threshold ≤ (s.book j).pending ∧
    x.inv.ops = [⟨c.config.asset,.transfer c.config.treasury actor (s.book j).pending⟩] ∧
    (v.book j).pending = 0 ∧ (v.book j).paid = (s.book j).paid + (s.book j).pending ∧
    (v.book j).count = (s.book j).count + 1 ∧
    ∀ who grant, execute c.config grant v j who .claim = none := by
  obtain ⟨owner,pos,limit,_,_,update⟩ := ReferralExecution.claimed app.executed
  obtain ⟨o,line,ops⟩ := app.payment
  cases line
  refine ⟨owner,pos,limit,ops,?_,?_,?_,ReferralExecution.no_repeat app.executed⟩ <;>
    simp [update,ReferralExecution.put,ReferralExecution.cleared]

/-- A subsequent payout for the same signed member requires new
    credit even with different signers, tags, approvals or grants. -/
theorem Applied.again {k : Fin m} {b : Approval n} {y : MultiSigner.Call n}
    {who : Fin n} {d' : Policy n}
    (first : Applied d c s x v a .claim actor j .claim)
    (ready : Ready c s) (later : History c.config v u)
    (next : Applied d' c u y z b .claim who k .claim)
    (same : a.ticket.args.lookup "member" = b.ticket.args.lookup "member") :
    j = k ∧ actor = who ∧ (v.book j).earned < (u.book j).earned := by
  have name := Option.some.inj (first.fields.1.symm.trans (same.trans next.fields.1))
  have id := Option.some.inj (first.fields.2.1.symm.trans
    ((congrArg c.identify name).trans next.fields.2.1))
  subst k
  obtain ⟨good,fixed,_⟩ := ReferralExecution.preserves ready.1 ready.2 first.executed
  have through := fixed.trans (ReferralExecution.accounting ready.1 good later).2.1
  have owner := first.payout.1
  have still := (through j (by rw [owner]; rfl)).1
  exact ⟨rfl,Option.some.inj (owner.symm.trans (still.symm.trans next.payout.1)),
    ReferralExecution.fresh_credit ready.1 ready.2 first.executed later next.executed⟩

end SoraSwap.ReferralPosted

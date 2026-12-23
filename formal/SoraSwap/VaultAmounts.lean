/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.VaultPosted

/-!
Principal accounting for each of the three posted vault actions. A claim
names a request, so the amount comes from the opening book. A transfer to
custody itself discharges that debt without changing the ledger.
-/
namespace SoraSwap.VaultAmounts
open Vault (State Event owed quantum obligations surplus retained)
open VaultExecution (Call)
open VaultExecution.Projection (execute)
open VaultPosted (Manager Route Ready Applied)
open VaultRelease (Later)
open VaultJournal (postings)
open AssetPermit (Approval)
open PostedHistory (Policy)

variable {n m : Nat} {c : Manager n m} {s z : State n m} {d : Policy n}
  {x : MultiSigner.Call n} {a : Approval n} {r : Route} {actor : Fin n}
  {i : Call m} {e : Event n m} {id : Fin m} {q : Nat}

def amount (s : State n m) : Call m → Nat
  | .deposit q | .request _ q => q
  | .claim id => owed s id

def event (s : State n m) (actor : Fin n) : Call m → Event n m
  | .deposit q => .deposit actor q
  | .request id q => .request actor id q
  | .claim id => .claim actor id (owed s id)

def Effect (c : Manager n m) (s z : State n m) (actor : Fin n) : Call m → Prop
  | .deposit q =>
    actor ≠ c.config.custody ∧
    z.ledger.balance c.config.underlying actor + q = s.ledger.balance c.config.underlying actor ∧
    z.ledger.balance c.config.underlying c.config.custody =
      s.ledger.balance c.config.underlying c.config.custody + q ∧
    z.ledger.balance c.config.share actor = s.ledger.balance c.config.share actor + q ∧
    z.ledger.supply c.config.share = s.ledger.supply c.config.share + q ∧
    z.assets = s.assets + q ∧ z.shares = s.shares + q ∧ z.pending = s.pending ∧
    z.request = s.request ∧ z.status = s.status
  | .request id q =>
    s.request id = none ∧ q % quantum c.config = 0 ∧
    z.request id = some ⟨actor,q,z.slot + s.delay⟩ ∧ z.status id = .waiting ∧
    z.ledger.balance c.config.share actor + q = s.ledger.balance c.config.share actor ∧
    z.ledger.supply c.config.share + q = s.ledger.supply c.config.share ∧
    z.ledger.balance c.config.underlying = s.ledger.balance c.config.underlying ∧
    z.assets + q = s.assets ∧ z.shares + q = s.shares ∧ z.pending = s.pending + q ∧
    (∀ j, j ≠ id → z.request j = s.request j ∧ z.status j = s.status j) ∧
    ∀ t, Later c.config z t → t.request id = some ⟨actor,q,z.slot + s.delay⟩
  | .claim id =>
    let q := owed s id
    (∃ due ≤ z.slot, s.request id = some ⟨actor,q,due⟩) ∧
    s.status id ≠ .paid ∧ q % quantum c.config = 0 ∧
    z.request = s.request ∧ z.status id = .paid ∧
    (∀ j, j ≠ id → z.status j = s.status j) ∧
    z.pending + q = s.pending ∧ z.assets = s.assets ∧ z.shares = s.shares ∧
    z.ledger.supply = s.ledger.supply ∧
    z.ledger.balance c.config.share = s.ledger.balance c.config.share ∧
    (actor ≠ c.config.custody →
      z.ledger.balance c.config.underlying actor = s.ledger.balance c.config.underlying actor + q ∧
      z.ledger.balance c.config.underlying c.config.custody + q =
        s.ledger.balance c.config.underlying c.config.custody) ∧
    (actor = c.config.custody → z.ledger = s.ledger) ∧
    ∀ t, Later c.config z t → t.status id = .paid ∧
      ∀ grant caller, execute c.config grant t caller (.claim id) = none

structure Amounts (c : Manager n m) (s z : State n m) (actor : Fin n)
    (i : Call m) (e : Event n m) : Prop where
  ready : Ready c z
  later : Later c.config s z
  monotone : s.slot ≤ z.slot
  delay : z.delay = s.delay
  positive : 0 < amount s i
  payment : e = event s actor i
  effect : Effect c s z actor i
  supply : ∀ coin, coin ≠ c.config.share → z.ledger.supply coin = s.ledger.supply coin
  frame : ∀ coin w, (coin = c.config.share → w ≠ actor) →
    (coin = c.config.underlying → w ≠ actor ∧ w ≠ c.config.custody) →
    z.ledger.balance coin w = s.ledger.balance coin w
  backing : z.assets + obligations z + surplus c.config z =
    z.ledger.balance c.config.underlying c.config.custody
  surplus : Vault.surplus c.config z = Vault.surplus c.config s + retained c.config e

theorem slot (app : Applied d c s x z a r actor i e) :
    z.slot = c.now a.ticket ∧ z.delay = s.delay := by
  obtain ⟨record,step⟩ := VaultExecution.sound app.executed
  cases record <;> cases step <;> exact ⟨rfl,rfl⟩

private theorem self {auth : Ledger.Admit n} {l t : Ledger.State n}
    {coin : Ledger.Asset} (paid : Ledger.step auth l ⟨coin,.transfer actor actor q⟩ = some t) :
    t = l := by
  have same (b : Ledger.Asset) :
      t.policy b = l.policy b ∧ t.supply b = l.supply b ∧ t.balance b = l.balance b := by
    by_cases eq : b = coin
    · subst b
      obtain ⟨balances,supply⟩ := Ledger.self_transfer paid
      exact ⟨Ledger.transfer_policy paid,supply,balances⟩
    · exact Ledger.frame paid _ eq
  have pol := funext fun b => (same b).1
  have sup := funext fun b => (same b).2.1
  have bal := funext fun b => (same b).2.2
  cases t
  cases l
  cases pol
  cases sup
  cases bal
  rfl

private theorem claim (ready : Ready c s)
    (app : Applied d c s x z a r actor (.claim id) (.claim actor id q)) :
    0 < owed s id ∧ q = owed s id ∧ Effect c s z actor (.claim id) := by
  have valid := ready.1.step (auth := x.inv.auth) (.advance s _ app.monotone)
  have moved := (VaultExecution.sound app.executed).2
  obtain ⟨⟨due,time,found⟩,pos,precise,paid,retired,assets,shares,supply,gain,_⟩ :=
    Vault.claim_exact valid.sound moved
  have unpaid : s.status id ≠ .paid := by
    obtain ⟨_,_,_,h,_⟩ := (VaultRelease.claim_iff valid).mp ⟨_,_,app.executed⟩
    exact h
  have record : s.request id = some ⟨actor,q,due⟩ := found
  have amountEq : owed s id = q := by simp [owed,unpaid,record]
  refine ⟨amountEq.symm ▸ pos,amountEq.symm,?_⟩
  rw [Effect]
  rw [amountEq]
  have saved := ((Later.refl _).next moved).saved found
  refine ⟨⟨due,by rw [(slot app).1]; exact time,record⟩,unpaid,precise,?_,paid,?_,
    retired,assets,shares,supply,?_,gain,?_,?_⟩
  · cases moved; rfl
  · intro j diff
    cases moved
    exact ite_eq_right diff
  · cases moved with
    | claim _ _ _ _ _ _ _ transfer => exact (Ledger.frame transfer _ c.config.distinct.symm).2.2
  · intro same
    subst actor
    cases moved with
    | claim _ _ _ _ _ _ _ transfer => exact self transfer
  · intro t later
    exact ⟨(later.saved saved.1).2.1 paid,VaultRelease.no_replay valid app.executed later⟩

private theorem changes (ready : Ready c s) (app : Applied d c s x z a r actor i e) :
    0 < amount s i ∧ e = event s actor i ∧ Effect c s z actor i := by
  have valid := ready.1.step (auth := x.inv.auth) (.advance s _ app.monotone)
  obtain ⟨record,move⟩ := VaultExecution.sound app.executed
  have before := ready.1.sound.supply
  have after := (valid.step move).sound.supply
  cases record with
  | deposit q =>
    obtain ⟨pos,diff,loss,gain,mint,assets,shares,pending⟩ := Vault.deposit_exact move
    refine ⟨pos,rfl,diff,loss,gain,mint,?_,assets,shares,pending,?_⟩
    · rw [after,before]; exact shares
    · cases move; exact ⟨rfl,rfl⟩
  | request id q =>
    obtain ⟨fresh,pos,precise,saved,waiting,burn,same,assets,shares,pending⟩ :=
      Vault.request_exact valid.sound move
    have found : z.request id = some ⟨actor,q,z.slot + s.delay⟩ := by
      rw [(slot app).1]
      exact saved
    refine ⟨pos,rfl,fresh,precise,found,waiting,burn,?_,same,assets,shares,pending,?_,
      fun _ later => (later.saved found).1⟩
    · rw [after,before]; exact shares
    · intro j diff
      cases move
      exact ⟨ite_eq_right diff,ite_eq_right diff⟩
  | claim id q =>
    obtain ⟨pos,eq,paid⟩ := claim ready app
    exact ⟨pos,congrArg (Event.claim actor id) eq,paid⟩

/-- Recover every posted instruction from the opening book, caller and input. -/
theorem payments (ready : Ready c s) (app : Applied d c s x z a r actor i e) :
    x.inv.ops = postings c.config (event s actor i) := by
  rw [app.payments,(changes ready app).2.1]

theorem amounts (ready : Ready c s) (app : Applied d c s x z a r actor i e) :
    Amounts c s z actor i e := by
  have tick := Vault.Step.advance (c := c.config) (auth := x.inv.auth) s _ app.monotone
  have valid := ready.1.step tick
  have move := (VaultExecution.sound app.executed).2
  have closing := valid.step move
  obtain ⟨pos,eq,changed⟩ := changes ready app
  obtain ⟨time,delay⟩ := slot app
  obtain ⟨posted,ran⟩ := VaultJournal.success app.executed
  rw [posted,eq] at ran
  have history (coin : Ledger.Asset) := AssetHistory.batch (a := coin) x.inv.entry ran
  have kept := Vault.custody_delta valid.sound move
  refine ⟨⟨closing,app.clean ready.2⟩,((Later.refl _).next tick).next move,
    by rw [time]; exact app.monotone,delay,pos,eq,changed,?_,?_,?_,kept⟩
  · intro coin other
    have supply := (history coin).supply
    cases i <;> simpa [AssetHistory.total,event,postings,Ledger.issued,
      Ledger.destroyed,Ne.symm other] using supply
  · intro coin w share underlying
    have balance := (history coin).wallets w
    by_cases first : coin = c.config.underlying
    · obtain ⟨person,custody⟩ := underlying first
      subst coin
      cases i <;> simpa [AssetHistory.total,event,postings,Ledger.debit,Ledger.credit,
        person,custody] using balance
    · by_cases second : coin = c.config.share
      · have person := share second
        subst coin
        cases i <;> simpa [AssetHistory.total,event,postings,Ledger.debit,Ledger.credit,
          person,Ne.symm first] using balance
      · cases i <;> simpa [AssetHistory.total,event,postings,Ne.symm first,Ne.symm second]
          using balance
  · rw [← closing.sound.pending]
    exact Nat.add_sub_of_le closing.sound.custody

/-- No custody shares or unpaid requests owned by custody. This does not
restrict the initial underlying surplus or ownership of paid requests. -/
def Outside (c : Manager n m) (s : State n m) : Prop :=
  s.ledger.balance c.config.share c.config.custody = 0 ∧
    ∀ id req, s.request id = some req → s.status id ≠ .paid → req.owner ≠ c.config.custody

theorem fresh (c : Manager n m) {l : Ledger.State n} (backed : Ledger.Backed l)
    (zero : l.supply c.config.share = 0) (height : Nat) :
    Outside c (Vault.initial c.config l height) := by
  refine ⟨?_,by simp [Vault.initial]⟩
  have total := (backed c.config.share).trans zero
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp (List.mem_finRange c.config.custody)
  rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
  change l.balance c.config.share c.config.custody = 0
  omega

/-- In this three-writer model only an existing share balance can
fund a custody burn. Only a prior custody request permits a self-claim. -/
theorem outside (report : Amounts c s z actor i e) (prior : Outside c s) :
    actor ≠ c.config.custody ∧ Outside c z ∧ surplus c.config z = surplus c.config s := by
  have effect := report.effect
  have pos := report.positive
  have distinct : actor ≠ c.config.custody := by
    cases i with
    | deposit => exact effect.1
    | request id q =>
      obtain ⟨_,_,_,_,burn,_⟩ := effect
      intro eq
      rw [eq,prior.1] at burn
      change 0 < q at pos
      omega
    | claim id =>
      obtain ⟨⟨_,_,found⟩,unpaid,_⟩ := effect
      exact prior.2 id _ found unpaid
  refine ⟨distinct,⟨?_,?_⟩,?_⟩
  · exact (report.frame _ _ (fun _ => distinct.symm)
      (fun same => False.elim (c.config.distinct.symm same))).trans prior.1
  · intro j req found unpaid
    cases i with
    | deposit =>
      obtain ⟨_,_,_,_,_,_,_,_,records,status⟩ := effect
      rw [records] at found
      rw [status] at unpaid
      exact prior.2 j _ found unpaid
    | request id q =>
      obtain ⟨_,_,new,_,_,_,_,_,_,_,others,_⟩ := effect
      by_cases same : j = id
      · subst j
        cases Option.some.inj (new.symm.trans found)
        exact distinct
      · rw [(others j same).1] at found
        rw [(others j same).2] at unpaid
        exact prior.2 j _ found unpaid
    | claim id =>
      obtain ⟨_,_,_,records,paid,others,_⟩ := effect
      have diff : j ≠ id := by intro eq; subst j; exact unpaid paid
      rw [records] at found
      rw [others j diff] at unpaid
      exact prior.2 j _ found unpaid
  · rw [report.surplus,report.payment]
    cases i <;> simp [event,retained,distinct]

/-- Scans exclude independent bearer-share transfers. In this interval
a fresh vault cannot develop a custody-owned redemption or change surplus. -/
theorem history {pop : SignerTimeline.Population} {xs : List (MultiSigner.Step pop n)}
    (initial : Ready c s) (prior : Outside c s)
    (ok : PostedHistory.scan (VaultPosted.step d c) s (PostedHistory.posted s.ledger xs) = some z) :
    Outside c z ∧ surplus c.config z = surplus c.config s := by
  let P := fun (u : State n m) (l : Ledger.State n) =>
    Ready c u ∧ u.ledger = l ∧ Outside c u ∧ surplus c.config u = surplus c.config s
  suffices P z (MultiSigner.ledger s.ledger xs) from this.2.2
  refine PostedHistory.preserves P ?_ ⟨initial,rfl,prior,rfl⟩ ok
  rintro u v x l t ⟨ready,rfl,before,equal⟩ _ ran step
  obtain ⟨ledger,_,_,_,_,_,app⟩ := VaultPosted.applied ran step
  have report := amounts ready app
  obtain ⟨_,after,stable⟩ := outside report before
  exact ⟨report.ready,ledger,after,stable.trans equal⟩

end SoraSwap.VaultAmounts

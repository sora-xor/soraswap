/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmCustody
import SoraSwap.AssetHistory

/-!
The principal journal of a successful farm history. Each transfer carries
its original admission policy. The source witnesses are public entrypoints
whose plans reach transfer. Call ordering and account identity have the
same host assumptions as FarmCustody. See FARM_JOURNAL.md.
-/
namespace SoraSwap.FarmJournal

open FarmCustody (Venue Rows Funds History reward)
open Staking.Farm (Farm Position)
open FarmLedger (Totals)
open Ledger (State Admit step)
open AssetAccess (Entry Reach approved origins)
open AssetTrace (Invocation execute Mapped Attributed)
open AssetHistory (Journal journal Reconciled)

variable {n : Nat}

inductive Method where
  | fund | stake | unstake | claim
  deriving DecidableEq

def Method.name : Method → String
  | .fund => "farms.farm.fund_rewards"
  | .stake => "farms.farm.stake"
  | .unstake => "farms.farm.unstake"
  | .claim => "farms.farm.claim"

abbrev Roots (names : List String) :=
  Method.fund.name ∈ names ∧ Method.stake.name ∈ names ∧
  Method.unstake.name ∈ names ∧ Method.claim.name ∈ names

abbrev Labels := Method → Entry

def Bound (entries : List Entry) (labels : Labels) : Prop :=
  ∀ m, labels m ∈ entries ∧ (labels m).name = m.name ∧
    Reach (labels m).plan .transfer ∧ (labels m).role = .assetOps

variable {entries : List Entry} {labels : Labels}

theorem bind (pass : approved entries) (roots : Roots (origins entries .transfer)) :
    ∃ labels, Bound entries labels := by
  obtain ⟨fund,stake,unstake,claim⟩ := roots
  obtain ⟨f,hf⟩ := (AssetAccess.origins_iff _).mp fund
  obtain ⟨s,hs⟩ := (AssetAccess.origins_iff _).mp stake
  obtain ⟨u,hu⟩ := (AssetAccess.origins_iff _).mp unstake
  obtain ⟨c,hc⟩ := (AssetAccess.origins_iff _).mp claim
  let label : Labels := fun m => match m with
    | .fund => f | .stake => s | .unstake => u | .claim => c
  have hit (m : Method) :
      label m ∈ entries ∧ (label m).name = m.name ∧ Reach (label m).plan .transfer := by
    cases m
    · exact hf
    · exact hs
    · exact hu
    · exact hc
  refine ⟨label,fun m => ?_⟩
  obtain ⟨mem,eq,path⟩ := hit m
  refine ⟨mem,eq,path,?_⟩
  apply Classical.byContradiction
  intro other
  have bad := (AssetAccess.exception pass mem path other).2
  rw [eq] at bad
  cases m <;> simp [Method.name,AssetAccess.stale,AssetAccess.sync] at bad

structure Payment (n : Nat) where
  method : Method
  caller : Fin n
  amount : Nat
  auth : Admit n

def operation (v : Venue n) (y : Payment n) : Ledger.Op n :=
  match y.method with
  | .fund => ⟨v.reward,.transfer y.caller v.treasury y.amount⟩
  | .stake => ⟨v.principal,.transfer y.caller v.treasury y.amount⟩
  | .unstake => ⟨v.principal,.transfer v.treasury y.caller y.amount⟩
  | .claim => ⟨v.reward,.transfer v.treasury y.caller y.amount⟩

def call (labels : Labels) (v : Venue n) (y : Payment n) : Invocation n :=
  ⟨labels y.method,y.auth,[operation v y]⟩

def row (labels : Labels) (v : Venue n) (y : Payment n) :=
  (labels y.method, operation v y)

/-- Each constructor uses the custody transition itself to compute all of
    its output indices. The list records order, including repetitions.
    Proof irrelevance means the final custody indices alone cannot recover
    a unique list. All the results below hold for every such trace. -/
inductive Trace (v : Venue n) (i : State n) :
    {s : State n} → {f : Farm} → {xs : Rows n} → {a : Totals} → {u : Funds n} →
    History v i s f xs a u → List (Payment n) → Prop
  | start (slot) : Trace v i (.start slot) []
  | register {s f xs a u ys} {past : History v i s f xs a u} (x : Fin n)
      (away : x ≠ v.treasury) (prior : Trace v i past ys) :
      Trace v i (.register x away past) ys
  | advance {s f xs a u ys} {past : History v i s f xs a u} (slot) (forward : f.slot ≤ slot)
      (prior : Trace v i past ys) : Trace v i (.advance slot forward past) ys
  | fund {s t f xs a u ys} {past : History v i s f xs a u} (slot) (forward : f.slot ≤ slot)
      (x : Fin n) (away : x ≠ v.treasury) (q) (positive : 0 < q) (aligned : v.tick ∣ q)
      (prior : Trace v i past ys) (auth : Admit n)
      (ok : step auth s ⟨v.reward,.transfer x v.treasury q⟩ = some t) :
      Trace v i (.fund slot forward x away q positive aligned past auth ok)
        (ys ++ [⟨.fund,x,q,auth⟩])
  | stake {s t f a u ys} (l r : Rows n) (x : Fin n) (away : x ≠ v.treasury)
      (p : Position) (q : Nat) (positive : 0 < q) {past : History v i s f (l ++ (x,p) :: r) a u}
      (prior : Trace v i past ys) (auth : Admit n)
      (ok : step auth s ⟨v.principal,.transfer x v.treasury q⟩ = some t) :
      Trace v i (.stake l r x away p q positive past auth ok) (ys ++ [⟨.stake,x,q,auth⟩])
  | unstake {s t f a u ys} (l r : Rows n) (x : Fin n) (away : x ≠ v.treasury)
      (p : Position) (q : Nat) (positive : 0 < q) (enough : q ≤ p.stake)
      {past : History v i s f (l ++ (x,p) :: r) a u} (prior : Trace v i past ys) (auth : Admit n)
      (ok : step auth s ⟨v.principal,.transfer v.treasury x q⟩ = some t) :
      Trace v i (.unstake l r x away p q positive enough past auth ok)
        (ys ++ [⟨.unstake,x,q,auth⟩])
  | accrueOnly {s f a u ys} (l r : Rows n) (x : Fin n) (p : Position)
      {past : History v i s f (l ++ (x,p) :: r) a u} (prior : Trace v i past ys) :
      Trace v i (.accrueOnly l r x p past) ys
  | pay {s t f a u ys} (l r : Rows n) (x : Fin n) (away : x ≠ v.treasury)
      (p : Position) (positive : 0 < reward v p) {past : History v i s f (l ++ (x,p) :: r) a u}
      (prior : Trace v i past ys) (auth : Admit n)
      (ok : step auth s ⟨v.reward,.transfer v.treasury x (reward v p)⟩ = some t) :
      Trace v i (.pay l r x away p positive past auth ok) (ys ++ [⟨.claim,x,reward v p,auth⟩])

variable {v : Venue n} {i s : State n} {f : Farm} {xs : Rows n} {a : Totals}
  {u : Funds n} {h : History v i s f xs a u} {ys : List (Payment n)}

theorem exists_trace (custody : History v i s f xs a u) :
    ∃ ys, Trace v i custody ys := by
  induction custody with
  | start slot => exact ⟨_,.start slot⟩
  | register x away _ ih => exact ih.elim fun _ prior => ⟨_,.register x away prior⟩
  | advance slot forward _ ih => exact ih.elim fun _ prior => ⟨_,.advance slot forward prior⟩
  | accrueOnly l r x p _ ih => exact ih.elim fun _ prior => ⟨_,.accrueOnly l r x p prior⟩
  | fund slot forward x away q pos aligned _ auth ok ih =>
    exact ih.elim fun _ prior => ⟨_,.fund slot forward x away q pos aligned prior auth ok⟩
  | stake l r x away p q pos _ auth ok ih =>
    exact ih.elim fun _ prior => ⟨_,.stake l r x away p q pos prior auth ok⟩
  | unstake l r x away p q pos enough _ auth ok ih =>
    exact ih.elim fun _ prior => ⟨_,.unstake l r x away p q pos enough prior auth ok⟩
  | pay l r x away p pos _ auth ok ih =>
    exact ih.elim fun _ prior => ⟨_,.pay l r x away p pos prior auth ok⟩

/-- Check the ordered list with each payment's own policy. Any refusal
    means this list cannot be a trace of successful payments. -/
def run (v : Venue n) (i : State n) : List (Payment n) → Option (State n)
  | [] => some i
  | y :: rest =>
    if y.caller ≠ v.treasury ∧ 0 < y.amount then
      (step y.auth i (operation v y)).bind fun t => run v t rest
    else none

theorem append (v : Venue n) (i : State n) (before after : List (Payment n)) :
    run v i (before ++ after) = (run v i before).bind (fun s => run v s after) := by
  induction before generalizing i with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.cons_append,run,ih]
    split
    · cases step y.auth i (operation v y) <;> rfl
    · rfl

theorem accepted (trace : Trace v i h ys) : run v i ys = some s := by
  induction trace with
  | start => rfl
  | register _ _ _ ih | advance _ _ _ ih | accrueOnly _ _ _ _ _ ih => exact ih
  | fund _ _ _ away _ pos _ _ _ ok ih | stake _ _ _ away _ _ pos _ _ ok ih
  | unstake _ _ _ away _ _ pos _ _ _ ok ih | pay _ _ _ away _ pos _ _ ok ih =>
    simp [append,ih,run,away,pos,operation,ok]

theorem mapped (binding : Bound entries labels) (v : Venue n) (ys : List (Payment n)) :
    Mapped entries (ys.map (call labels v)) := by
  intro x member
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp member
  refine ⟨(binding y.method).1,?_⟩
  intro op hit
  obtain rfl := List.mem_singleton.mp hit
  have path := (binding y.method).2.2.1
  change Reach _ (AssetTrace.kind (operation v y).action)
  unfold operation
  split <;> exact path

private theorem head {y : Payment n} (ok : run v i (y :: ys) = some s) :
    y.caller ≠ v.treasury ∧ 0 < y.amount ∧
    ∃ t, step y.auth i (operation v y) = some t ∧ run v t ys = some s := by
  by_cases good : y.caller ≠ v.treasury ∧ 0 < y.amount
  · refine ⟨good.1,good.2,?_⟩
    simpa [run,good,Option.bind_eq_some_iff] using ok
  · simp [run,good] at ok

theorem posted (labels : Labels) (ok : run v i ys = some s) :
    execute i (ys.map (call labels v)) = s ∧
    journal i (ys.map (call labels v)) = ys.map (row labels v) := by
  induction ys generalizing i with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons y rest ih =>
    obtain ⟨_,_,t,yes,later⟩ := head ok
    obtain ⟨out,log⟩ := ih later
    simp [call,execute,Ledger.commit,journal,Ledger.run,yes,row,out,log]

/-- A cut at an exact position, including either of two identical rows.
    The grant is for this occurrence in its own intermediate ledger. -/
def Admitted (labels : Labels) (v : Venue n) (i s : State n)
    (before : List (Payment n)) (y : Payment n) (after : List (Payment n)) :=
  let u := execute i (before.map (call labels v))
  let o := operation v y
  y.caller ≠ v.treasury ∧ 0 < y.amount ∧ y.auth u o = true ∧
  ∃ t, step y.auth u o = some t ∧ execute t (after.map (call labels v)) = s ∧
    ∀ x, Ledger.debit x o.action ≤ u.balance o.asset x ∧
      t.balance o.asset x + Ledger.debit x o.action = u.balance o.asset x + Ledger.credit x o.action

theorem atPayment (labels : Labels) (ok : run v i ys = some s)
    {before after : List (Payment n)} {y : Payment n} (split : ys = before ++ y :: after) :
    Admitted labels v i s before y after := by
  rw [split,append] at ok
  obtain ⟨u,earlier,now⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨away,pos,t,yes,later⟩ := head now
  obtain ⟨grant,wallets,_⟩ := Ledger.exact_step yes
  unfold Admitted
  rw [(posted labels earlier).1]
  exact ⟨away,pos,grant,t,yes,(posted labels later).1,wallets⟩

/-- A refused singleton call never posts a journal row. -/
theorem refused (labels : Labels) {y : Payment n} (no : step y.auth i (operation v y) = none)
    (tail : List (Invocation n)) :
    execute i (call labels v y :: tail) = execute i tail ∧
    journal i (call labels v y :: tail) = journal i tail := by
  simp [execute,call,journal,Ledger.commit,Ledger.run,no]

/-- Sum transfers by public entry name, even when the assets coincide. -/
def volume (m : Method) (log : Journal n) : Nat :=
  (log.map fun r => if r.1.name = m.name then
    match r.2.action with
    | .transfer _ _ q => q
    | _ => 0
    else 0).sum

structure Counts (a : Totals) (log : Journal n) : Prop where
  funding : volume .fund log = a.funded
  deposits : volume .stake log = a.deposited
  withdrawals : volume .unstake log = a.returned
  claims : volume .claim log = a.distributed

private theorem add (binding : Bound entries labels)
    (m : Method) (log : Journal n) (v : Venue n) (y : Payment n) :
    volume m (log ++ [row labels v y]) =
      volume m log + if y.method = m then y.amount else 0 := by
  have name := (binding y.method).2.1
  simp [volume,List.sum_append,row,name]
  cases e : y.method <;> cases m <;> simp [operation,e,Method.name]

theorem counts (binding : Bound entries labels) (trace : Trace v i h ys) :
    Counts a (ys.map (row labels v)) := by
  induction trace with
  | start => constructor <;> rfl
  | register _ _ _ ih | advance _ _ _ ih | accrueOnly _ _ _ _ _ ih => exact ih
  | fund _ _ _ _ _ _ _ _ _ _ ih | stake _ _ _ _ _ _ _ _ _ _ ih
  | unstake _ _ _ _ _ _ _ _ _ _ _ ih | pay _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨fund,deposit,take,claim⟩ := ih
    constructor <;> simp only [List.map_append,List.map_singleton,add binding,
      fund,deposit,take,claim,FarmLedger.move] <;> simp <;> omega

structure Result (entries : List Entry) (labels : Labels) (v : Venue n) (i s : State n)
    (a : Totals) (ys : List (Payment n)) : Prop where
  mapped : Mapped entries (ys.map (call labels v))
  ledger : execute i (ys.map (call labels v)) = s
  ordered : journal i (ys.map (call labels v)) = ys.map (row labels v)
  volumes : Counts a (journal i (ys.map (call labels v)))
  reconciled : ∀ asset, Reconciled asset i s (journal i (ys.map (call labels v)))
  recorded : ∀ e o, (e,o) ∈ journal i (ys.map (call labels v)) →
    Attributed entries e o ∧ AssetTrace.Event i (ys.map (call labels v))
      (fun root op => root = e ∧ op = o)
  grants : ∀ before y after, ys = before ++ y :: after →
    Admitted labels v i s before y after

theorem reconcile (pass : approved entries) (binding : Bound entries labels)
    (trace : Trace v i h ys) : Result entries labels v i s a ys := by
  have paths := mapped binding v ys
  have ok := accepted trace
  obtain ⟨out,order⟩ := posted labels ok
  obtain ⟨flow,attribution⟩ := AssetHistory.exact_history pass i _ paths
  rw [out] at flow
  exact ⟨paths,out,order,order.symm ▸ counts binding trace,flow,attribution,
    fun _ _ _ split => atPayment labels ok split⟩

def Checked (entries : List Entry) : Prop :=
  ∃ labels, Bound entries labels ∧
  ∀ {n : Nat} {v : Venue n} {i s : State n} {f : Farm} {xs : Rows n} {a : Totals}
    {u : Funds n} (h : History v i s f xs a u),
    (∃ ys, Trace v i h ys) ∧
    ∀ ys, Trace v i h ys → Result entries labels v i s a ys

theorem checked (pass : approved entries) (roots : Roots (origins entries .transfer)) :
    Checked entries := by
  obtain ⟨labels,binding⟩ := bind pass roots
  refine ⟨labels,binding,?_⟩
  intro n v i s f xs a u h
  exact ⟨exists_trace h,fun _ trace => reconcile pass binding trace⟩

end SoraSwap.FarmJournal

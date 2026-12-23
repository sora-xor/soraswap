/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xDisclosure

/-!
Replay the atomic ledger model for any sequence of the four hub requests.
Accumulate committed operations only. An attempted service on a rejected
path belongs to the separate partial-execution and disclosure results.
-/
namespace SoraSwap.CodeC10N3xJournal
open N3xExecution.Projection
open N3xExecution (Invariant collected charge)
open CodeC10N3xBatch (settle)
open CodeC10N3xCaller (Certified)
open CodeC10N3xDisclosure (Pair packet History combine approve Safe)
open CodeC10Policy (Loaded)
open CodeC10Image (File)
open CodePublicFrame (Names)
open CodeQuoteEval (Table Scales)
open CodeC10Privacy (stream)

structure Attempt (n : Nat) where
  ctx : Context n
  input : Input n
  scratch : Table
  depth : Nat

structure Snapshot (n : Nat) where
  book : Book
  ledger : Ledger.State n
  paid : Nat

structure Result (n : Nat) where
  final : Snapshot n
  ops : List (Ledger.Op n)
  accepted : List Bool

variable {n : Nat} {x : Loaded} {c : Config n} {sc : Nat → Option Nat}
  {s : Snapshot n} {a : Attempt n} {p : Plan n} {m : Ledger.State n} {xs : List (Attempt n)}

def applyCall (f : File) (c : Config n) (sc : Nat → Option Nat) (s : Snapshot n) (a : Attempt n) :=
  settle f c a.ctx s.book s.ledger sc a.scratch a.depth a.input

def update (s : Snapshot n) (a : Attempt n) (p : Plan n) (m : Ledger.State n) : Snapshot n :=
  ⟨p.book,m,s.paid + collected a.input p⟩

def run (f : File) (c : Config n) (sc : Nat → Option Nat) :
    Snapshot n → List (Attempt n) → Result n
  | s,[] => ⟨s,[],[]⟩
  | s,a :: rest =>
    match applyCall f c sc s a with
    | none =>
      let out := run f c sc s rest
      {out with accepted := false :: out.accepted}
    | some (p,m) =>
      let out := run f c sc (update s a p m) rest
      ⟨out.final,p.ops ++ out.ops,true :: out.accepted⟩

def authorized (c : Config n) (coin : Ledger.Asset) (who : Fin n) (a : Attempt n) :=
  if a.ctx.initialized ∧ a.ctx.assetOps ∧ who = a.ctx.actor then
    match a.input with
    | .deposit x y z => N3xLedger.totalAt c.hub coin x y z
    | .burn q => if c.hub.token = coin then q else 0
    | .claimFees _ | .tolerance _ => 0
  else 0

def ownerOnly (c : Config n) (a : Attempt n) : Prop :=
  match a.input with
  | .claimFees dst => a.ctx.actor = c.owner ∧ dst ≠ c.hub.vault
  | .tolerance bps => a.ctx.actor = c.owner ∧ 0 ≤ bps ∧ bps ≤ 10000
  | _ => True

def permitted (c : Config n) (xs : List (Attempt n)) (out : Result n) :=
  xs.length = out.accepted.length ∧
    ∀ a, (a,true) ∈ xs.zip out.accepted → a.ctx.assetOps ∧ a.ctx.initialized ∧ ownerOnly c a

theorem applied (ok : Certified x) (precision : Scales c sc)
    (ran : applyCall x.file c sc s a = some (p,m)) :
    execute c a.ctx s.book s.ledger a.input = some (p,m) :=
  (CodeC10N3xBatch.agrees ok.ready precision).symm.trans ran

theorem owner (ran : execute c a.ctx s.book s.ledger a.input = some (p,m)) : ownerOnly c a := by
  unfold ownerOnly
  cases h : a.input with
  | deposit | burn => trivial
  | claimFees =>
    rw [h] at ran
    obtain ⟨⟨_,_,auth,dst,_⟩,_⟩ := N3xExecution.claim_iff.mp ran
    exact ⟨auth,dst⟩
  | tolerance =>
    rw [h] at ran
    obtain ⟨⟨_,_,auth,lo,hi⟩,_⟩ := N3xExecution.tolerance_iff.mp ran
    exact ⟨auth,lo,hi⟩

theorem access (ok : Certified x) (precision : Scales c sc) :
    permitted c xs (run x.file c sc s xs) := by
  induction xs generalizing s with
  | nil => simp [permitted,run]
  | cons a rest ih =>
    rw [run]
    cases h : applyCall x.file c sc s a with
    | none =>
      obtain ⟨len,rights⟩ := ih (s := s)
      simpa [permitted,len] using rights
    | some pair =>
      obtain ⟨p,m⟩ := pair
      have ran := applied ok precision h
      obtain ⟨one,two⟩ := N3xExecution.authorized ran
      obtain ⟨len,rights⟩ := ih (s := update s a p m)
      refine ⟨congrArg Nat.succ len,fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with eq | later
      · have same := (Prod.mk.inj eq).1
        exact same.symm ▸ (show a.ctx.assetOps ∧ a.ctx.initialized ∧ ownerOnly c a from
          ⟨one,two,owner ran⟩)
      · exact rights _ later

theorem custody (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid) :
    let t := (run x.file c sc s xs).final
    Invariant c t.book t.ledger t.paid ∧ s.paid ≤ t.paid := by
  induction xs generalizing s with
  | nil => exact ⟨prior,Nat.le_refl _⟩
  | cons a rest ih =>
    rw [run]
    cases h : applyCall x.file c sc s a with
    | none => exact ih prior
    | some pair =>
      obtain ⟨p,m⟩ := pair
      have live := N3xExecution.advances prior (applied ok precision h)
      obtain ⟨inv,le⟩ := ih (s := update s a p m) live
      exact ⟨inv,Nat.le_trans (Nat.le_add_right s.paid _) le⟩

theorem bound (ok : Certified x) (precision : Scales c sc)
    {who : Fin n} (outside : who ≠ c.hub.vault) (coin : Ledger.Asset) :
    s.ledger.balance coin who ≤ (run x.file c sc s xs).final.ledger.balance coin who +
      (xs.map (authorized c coin who)).sum := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a rest ih =>
    rw [run,List.map_cons,List.sum_cons]
    cases h : applyCall x.file c sc s a with
    | none =>
      have before := ih (s := s)
      simp only
      omega
    | some pair =>
      obtain ⟨p,m⟩ := pair
      have ran := applied ok precision h
      obtain ⟨auth,init⟩ := N3xExecution.authorized ran
      have same : charge c a.ctx s.book coin who a.input = authorized c coin who a := by
        unfold authorized
        cases a.input <;> simp only [charge,ite_eq_right outside,Nat.add_zero]
        all_goals by_cases eq : who = a.ctx.actor <;> simp [auth,init,eq]
      have bal := N3xExecution.balances ran coin who
      rw [same] at bal
      have tail := ih (s := update s a p m)
      change m.balance coin who ≤ _ at tail
      simp only
      omega

open Accounting (sumFor)
open Ledger (debit credit destroyed issued)

def Reconciled (s : Snapshot n) (out : Result n) :=
  ∀ coin who,
    out.final.ledger.balance coin who + sumFor coin (debit who) out.ops =
      s.ledger.balance coin who + sumFor coin (credit who) out.ops ∧
    out.final.ledger.supply coin + sumFor coin destroyed out.ops =
      s.ledger.supply coin + sumFor coin issued out.ops

theorem accounting (ok : Certified x) (precision : Scales c sc) :
    Reconciled s (run x.file c sc s xs) := by
  induction xs generalizing s with
  | nil => exact fun _ _ => ⟨rfl,rfl⟩
  | cons a rest ih =>
    rw [run]
    cases h : applyCall x.file c sc s a with
    | none => exact ih
    | some pair =>
      obtain ⟨p,m⟩ := pair
      intro coin who
      have front := Accounting.exact_batch coin who
        (N3xExecution.executed.mp (applied ok precision h)).2
      have tail := ih (s := update s a p m) coin who
      change m.balance coin who + _ = _ ∧ _ at front
      simp only [show (update s a p m).ledger = m from rfl] at tail
      simp only [sumFor,List.map_append,List.sum_append] at front tail ⊢
      constructor <;> omega

/-- A failed operation anywhere in a prepared batch contributes no
entries, fees or state changes, even when followed by further attempts. -/
theorem rollback (ok : Certified x) (precision : Scales c sc)
    (prep : prepare c a.ctx s.book a.input = some p)
    {left right : List (Ledger.Op n)} {op : Ledger.Op n}
    (split : p.ops = left ++ op :: right)
    (before : Ledger.run a.ctx.auth s.ledger left = some m)
    (fail : Ledger.step a.ctx.auth m op = none) :
    let tail := run x.file c sc s xs
    run x.file c sc s (a :: xs) = {tail with accepted := false :: tail.accepted} := by
  have rejected := (N3xExecution.rollback prep split before fail).1
  rw [run,applyCall,CodeC10N3xBatch.agrees ok.ready precision,rejected]

open CodeC10N3xExecution (Normal Observed readback)
open CodeC10N3xBatch (Site Visit)
open CodeC10N3xGuards (Decision trading)
open CodeC10N3xTrace (Choices Writes)

variable {names : Names n} {scope : String}

/-- The symbolic observer at all active sites of a trading method
shares one caller bank history. The tolerance setter emits nothing. -/
def Corresponds (x : Loaded) (c : Config n) (s : Snapshot n) (a : Attempt n)
    (choose : Choices) (out : Writes) (v : Site → Visit CodeSelection.Expr) :=
  (trading a.input →
    let r := CodeC10N3xCaller.select c s.book a.input
    choose = CodeC10N3xCaller.choice r ∧ out = CodeC10N3xCaller.writes x.file r ∧
    CodeC10N3xCaller.Compared x c s.book a.input r ∧ CodeC10N3xCaller.Shared x r v) ∧
  (¬ trading a.input → out = [])

theorem observe (ok : Certified x) (precision : Scales c sc)
    (ran : applyCall x.file c sc s a = some (p,m)) (names : Names n) (scope : String) :
    ∃ choice out, ∃ v : Site → Visit CodeSelection.Expr,
      Decision x c s.book a.input choice ∧ Normal x a.input choice out ∧
      Observed x names c a.ctx s.book a.input scope out v ∧
      Corresponds x c s a choice out v ∧
      (out.map (readback x v)).mapM combine = some (p.ops.map (packet names scope)) := by
  have prep := (N3xExecution.executed.mp (applied ok precision ran)).1
  by_cases live : trading a.input
  · obtain ⟨cmp,path,_,_,v,shared,obs,_⟩ :=
      CodeC10N3xCaller.together ok live prep names scope
    exact ⟨_,_,v,cmp.decision,path,obs,⟨fun _ => ⟨rfl,rfl,cmp,shared⟩,
      fun denied => (denied live).elim⟩,
      CodeC10N3xDisclosure.whole ok.toVerified cmp.decision prep path obs⟩
  · obtain ⟨choice,d,path⟩ := CodeC10N3xExecution.realizable ok.toVerified prep
    obtain ⟨v,every⟩ := CodeC10N3xObserver.reached ok.ready names c a.ctx s.book a.input scope
    have obs : Observed x names c a.ctx s.book a.input scope
        (CodeC10N3xTrace.visits c a.ctx s.book a.input) v := fun i _ => every i
    refine ⟨choice,_,v,d,path,obs,⟨fun yes => (live yes).elim,?_⟩,
      CodeC10N3xDisclosure.whole ok.toVerified d prep path obs⟩
    intro _
    cases h : a.input <;> rw [h] at live <;> first | rfl | exact (live trivial).elim

theorem recorded (ok : Certified x) (precision : Scales c sc) (names : Names n) (scope : String) :
    let ps := (run x.file c sc s xs).ops.map (packet names scope)
    ∃ records : List (Option Pair), History x ps records ∧ records.mapM combine = some ps := by
  induction xs generalizing s with
  | nil => exact ⟨[],.done [],rfl⟩
  | cons a rest ih =>
    rw [run]
    cases h : applyCall x.file c sc s a with
    | none => exact ih
    | some pair =>
      obtain ⟨p,m⟩ := pair
      have prep := (N3xExecution.executed.mp (applied ok precision h)).1
      obtain ⟨_,_,_,d,path,hit,_,front⟩ := observe ok precision h names scope
      obtain ⟨records,hist,tail⟩ := ih (s := update s a p m)
      simp only [List.map_append]
      exact ⟨_,.more d prep path hit hist,by rw [List.mapM_append,front,tail]; rfl⟩

theorem committed (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid)
    {codec : ResponseTokens.Codecs} {keys : ClientEcho.Credentials}
    {pop : SignerTimeline.Population} {es : List (SignerTimeline.Event pop)}
    {idle : List Nat} {texts : List String}
    (approved : approve codec keys es idle texts
      ((run x.file c sc s xs).ops.map (packet names scope)) = true) :
    let out := run x.file c sc s xs
    let final := out.final
    let ps := out.ops.map (packet names scope)
    permitted c xs out ∧ Reconciled s out ∧
    Invariant c final.book final.ledger final.paid ∧ s.paid ≤ final.paid ∧
    (∀ who, who ≠ c.hub.vault → ∀ coin,
      s.ledger.balance coin who ≤ final.ledger.balance coin who +
        (xs.map (authorized c coin who)).sum) ∧
    ∃ records : List (Option Pair), History x ps records ∧ records.mapM combine = some ps ∧
      ∀ ch b, List.IsPrefix b (stream ch ps) → Safe codec es idle texts b := by
  obtain ⟨inv,le⟩ := custody (xs := xs) ok precision prior
  obtain ⟨records,hist,eq⟩ := recorded (s := s) (xs := xs) ok precision names scope
  exact ⟨access ok precision,accounting ok precision,inv,le,fun _ outside => bound ok precision outside,
    records,hist,eq,fun ch b cut => CodeC10N3xDisclosure.protectedPrefix approved ch cut⟩

end SoraSwap.CodeC10N3xJournal

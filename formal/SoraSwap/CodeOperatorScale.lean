/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorHistory
import SoraSwap.LedgerScale

/-! Precise ledger payments, service cash and vault obligations under a
stable scale for each definition. Transfer alignment comes from ledger
admission. A request checks its own amount before changing pending bonds. -/
namespace SoraSwap.CodeOperatorScale
open OperatorExecution (Context Call Flow Result Service State Sound Solvent amountAt allocation owed)
open OperatorExecution.Projection (initial execute applyCall prepare move put)
open CodeOperatorHistory (Attempt run journal payments packets)
open Ledger (Op Asset Admit)
open LedgerScale (tick Safe AtScale checked)

variable {n m : Nat} {sc : Asset → Nat} {s : State n m} {a : Attempt n m}
  {out : Result n m} {xs : List (Attempt n m)}

theorem positive (sc : Asset → Nat) (coin : Asset) : 0 < tick sc coin :=
  Nat.pow_pos (by decide)

def enforce (sc : Asset → Nat) (a : Attempt n m) :=
  {a with ctx := {a.ctx with auth := checked sc a.ctx.auth}}

def Precise (sc : Asset → Nat) (a : Attempt n m) :=
  ∀ l o, a.ctx.auth l o = true → LedgerScale.Aligned sc o

def Aligned (sc : Asset → Nat) (s : State n m) :=
  ∀ i x, s.book i = some x →
    tick sc x.terms.bond ∣ x.funds.bondCash ∧ tick sc x.terms.fee ∣ x.funds.feeCash

def Fits (sc : Asset → Nat) (ops : List (Op n)) :=
  ∀ o ∈ ops, AtScale (sc o.asset) (LedgerScale.amount o.action)

theorem enforced (sc : Asset → Nat) (a : Attempt n m) : Precise sc (enforce sc a) := by
  intro l o yes
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2).1

theorem retained (t : State n m) (policy : Precise sc a) :
    Precise sc (CodeOperatorHistory.protect t a) :=
  fun l o yes => policy l o (Bool.and_eq_true_iff.mp yes).1

theorem restrict (s : State n m) (policy : ∀ a ∈ xs, Precise sc a) :
    ∀ a ∈ CodeOperatorHistory.restrict (tick sc) s xs, Precise sc a := by
  induction xs generalizing s with
  | nil => simp [CodeOperatorHistory.restrict]
  | cons a xs ih =>
    simp only [CodeOperatorHistory.restrict,List.mem_cons]
    intro b hit
    rcases hit with rfl | inside
    · exact retained s (policy _ (by simp))
    · exact ih _ (fun x mem => policy x (List.mem_cons_of_mem _ mem)) _ inside

private theorem transfer {u v : Ledger.State n} (safe : Safe sc u) (policy : Precise sc a)
    {coin : Asset} {src dst : Fin n} {q : Nat}
    (ran : Ledger.step a.ctx.auth u ⟨coin,.transfer src dst q⟩ = some v) :
    Safe sc v ∧ AtScale (sc coin) q := by
  have aligned := policy _ _ (Ledger.exact_step ran).1
  have room : LedgerScale.Budget sc u [⟨coin,.transfer src dst q⟩] := by
    constructor
    · simpa using aligned
    intro b
    simpa [LedgerScale.gross,Ledger.issued] using safe.capacity b
  exact ⟨LedgerScale.preserve safe aligned (safe.capacity coin) ran,
    LedgerScale.op_fits safe room ran⟩

private theorem paid {u v : Ledger.State n} {flow : Flow n} (safe : Safe sc u)
    (policy : Precise sc a) (ran : move a.ctx.auth u flow = some v) :
    Safe sc v ∧ Fits sc (payments flow) := by
  cases flow with
  | none => cases ran; exact ⟨safe,by simp [Fits,payments]⟩
  | deposit | release =>
    all_goals
      rw [move] at ran
      split at ran
      · obtain ⟨next,exactValue⟩ := transfer safe policy ran
        exact ⟨next,by simpa [Fits,payments,LedgerScale.amount] using exactValue⟩
      · contradiction

private theorem service {x : Service n} {delay : Option Nat} {p : OperatorExecution.Plan n}
    {task : OperatorExecution.Task} {ctx : Context n}
    (prior : tick sc x.terms.bond ∣ x.funds.bondCash ∧ tick sc x.terms.fee ∣ x.funds.feeCash)
    (plan : prepare (tick sc) delay ctx x task = some p) (fits : Fits sc (payments p.flow)) :
    tick sc p.next.terms.bond ∣ p.next.funds.bondCash ∧
      tick sc p.next.terms.fee ∣ p.next.funds.feeCash := by
  cases task <;> simp only [prepare] at plan <;> split at plan <;> try contradiction
  all_goals
    cases plan
    first | exact prior | skip
  all_goals
    simp only [Fits,payments,List.mem_singleton,forall_eq,LedgerScale.amount] at fits
    have unit := ((LedgerScale.atScale_iff fits.1).mp fits).1
    first
    | exact ⟨Nat.dvd_add prior.1 unit,prior.2⟩
    | exact ⟨Nat.dvd_sub prior.1 unit,prior.2⟩
    | exact ⟨prior.1,Nat.dvd_add prior.2 unit⟩
    | exact ⟨prior.1,Nat.dvd_sub prior.2 unit⟩

theorem safeStep (safe : Safe sc s.ledger) (rows : Aligned sc s) (policy : Precise sc a)
    (ok : execute (tick sc) a.ctx s a.call = some out) :
    Safe sc out.state.ledger ∧ Aligned sc out.state ∧ Fits sc (payments out.receipt.flow) := by
  obtain ⟨next,fit⟩ := paid safe policy (CodeOperatorHistory.moved ok)
  refine ⟨next,?_,fit⟩
  cases call : a.call <;> rw [call] at ok
  case register i terms =>
    obtain ⟨_,_,_,rfl⟩ := OperatorExecution.registered ok
    intro j x seen
    by_cases eq : j = i
    · simp only [put,eq,ite_true,Option.some.injEq] at seen
      cases seen
      exact ⟨Nat.dvd_zero _,Nat.dvd_zero _⟩
    · exact rows j x (by simpa [put,eq] using seen)
  case setDelay =>
    obtain ⟨_,_,_,rfl⟩ := OperatorExecution.delay_change ok
    exact rows
  case act i task =>
    obtain ⟨x,p,l,old,plan,_,rfl⟩ := OperatorExecution.acted ok
    intro j y seen
    by_cases eq : j = i
    · simp only [put,eq,ite_true,Option.some.injEq] at seen
      cases seen
      exact service (rows i x old) plan fit
    · exact rows j y (by simpa [put,eq] using seen)

theorem safeRun (safe : Safe sc s.ledger) (rows : Aligned sc s)
    (policy : ∀ a ∈ xs, Precise sc a) :
    let last := (run (tick sc) s xs).1
    Safe sc last.ledger ∧ Aligned sc last ∧ Fits sc (packets (journal (tick sc) s xs)) := by
  induction xs generalizing s with
  | nil => exact ⟨safe,rows,by simp [Fits,packets,journal]⟩
  | cons a xs ih =>
    have tail : ∀ x ∈ xs, Precise sc x := fun x hit => policy x (List.mem_cons_of_mem _ hit)
    cases hit : execute (tick sc) a.ctx s a.call with
    | none =>
      simpa [run,journal,applyCall,hit,packets,payments,OperatorExecution.Projection.silent] using
        ih safe rows tail
    | some out =>
      obtain ⟨next,aligned,fit⟩ := safeStep safe rows (policy a (by simp)) hit
      obtain ⟨done,final,rest⟩ := ih next aligned tail
      simp only [run,journal,applyCall,hit,Option.getD_some,packets,List.flatMap_cons]
      refine ⟨done,final,fun o mem => ?_⟩
      exact (List.mem_append.mp mem).elim (fit o) (rest o)

theorem checkedRun (safe : Safe sc s.ledger) (rows : Aligned sc s) (xs : List (Attempt n m)) :
    let acts := xs.map (enforce sc)
    let last := (run (tick sc) s acts).1
    Safe sc last.ledger ∧ Aligned sc last ∧ Fits sc (packets (journal (tick sc) s acts)) :=
  safeRun safe rows (by
    intro a mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact enforced sc x)

private theorem allocated (rows : Aligned sc s) (coin : Asset) (who : Fin n) (id : Fin m) :
    tick sc coin ∣ ((s.book id).map (allocation coin who)).getD 0 := by
  cases seen : s.book id with
  | none => exact Nat.dvd_zero _
  | some x =>
    have h := rows id x seen
    simp only [Option.map_some,Option.getD_some,allocation,amountAt]
    apply Nat.dvd_add
    · split
      · rename_i same
        rw [same.1]; exact h.1
      · exact Nat.dvd_zero _
    · split
      · rename_i same
        rw [same.1]; exact h.2
      · exact Nat.dvd_zero _

theorem reserves (safe : Safe sc s.ledger) (rows : Aligned sc s)
    (held : Solvent s) (coin : Asset) (who : Fin n) :
    AtScale (sc coin) (owed s coin who) ∧
      AtScale (sc coin) (CodeOperatorHistory.free s coin who) := by
  have aligned : tick sc coin ∣ owed s coin who := by
    unfold owed
    induction List.finRange m with
    | nil => exact Nat.dvd_zero _
    | cons i xs ih => exact Nat.dvd_add (allocated rows coin who i) ih
  have bound := Nat.lt_of_le_of_lt (LedgerScale.balance_bound safe.backed coin who)
    (safe.capacity coin)
  exact ⟨LedgerScale.atScale (safe.digits _) aligned (Nat.lt_of_le_of_lt (held coin who) bound),
    LedgerScale.atScale (safe.digits _) (Nat.dvd_sub (safe.balance coin who) aligned)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound)⟩

theorem covered {x : Service n} {i : Fin m} (held : Solvent s) (seen : s.book i = some x)
    (coin : Asset) (who : Fin n) :
    allocation coin who x ≤ s.ledger.balance coin who := by
  apply Nat.le_trans _ (held coin who)
  have mem : allocation coin who x ∈
      (List.finRange m).map (fun j => ((s.book j).map (allocation coin who)).getD 0) :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,by simp [seen]⟩
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  rw [owed,e,List.sum_append,List.sum_cons]
  omega

theorem quantities (safe : Safe sc s.ledger) (sound : Sound (tick sc) s) (rows : Aligned sc s)
    (held : Solvent s) (i : Fin m) (x : Service n) (seen : s.book i = some x) :
    AtScale (sc x.terms.bond) x.funds.bonded ∧ AtScale (sc x.terms.bond) x.funds.pending ∧
      AtScale (sc x.terms.bond) x.funds.bondCash ∧ AtScale (sc x.terms.fee) x.funds.fees ∧
      AtScale (sc x.terms.fee) x.funds.feeCash := by
  have allocatedUnits := rows i x seen
  have serviceOK := (sound.records i x seen).funds
  have cash := serviceOK.1
  have pending : tick sc x.terms.bond ∣ x.funds.pending := serviceOK.2.1
  have bonded : tick sc x.terms.bond ∣ x.funds.bonded := by
    rw [Nat.dvd_add_iff_left pending,← cash]
    exact allocatedUnits.1
  have bound (coin : Asset) (who : Fin n) := Nat.lt_of_le_of_lt (covered held seen coin who)
    (Nat.lt_of_le_of_lt (LedgerScale.balance_bound safe.backed coin who) (safe.capacity coin))
  have bond := bound x.terms.bond x.terms.bondVault
  have fee := bound x.terms.fee x.terms.feeVault
  simp only [allocation,amountAt,and_self,ite_true] at bond fee
  have feeOK : AtScale (sc x.terms.fee) x.funds.feeCash :=
    LedgerScale.atScale (safe.digits _) allocatedUnits.2 (by omega)
  exact ⟨LedgerScale.atScale (safe.digits _) bonded (by omega),
    LedgerScale.atScale (safe.digits _) pending (by omega),
    LedgerScale.atScale (safe.digits _) allocatedUnits.1 (by omega),
    serviceOK.2.2.1 ▸ feeOK,feeOK⟩

def guarded (sc : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :=
  CodeOperatorHistory.restrict (tick sc) s (xs.map (enforce sc))

theorem started {l : Ledger.State n} (safe : Safe sc l) (xs : List (Attempt n m)) :
    let acts := guarded sc (initial l) xs
    let last := (run (tick sc) (initial l) acts).1
    Solvent last ∧ Sound (tick sc) last ∧ last.ledger.supply = l.supply ∧ Safe sc last.ledger ∧
      Aligned sc last ∧ Fits sc (packets (journal (tick sc) (initial l) acts)) := by
  obtain ⟨sound,held⟩ := OperatorExecution.initialized (tick sc) m safe.backed
  obtain ⟨lastHeld,lastSound,_,supply⟩ :=
    CodeOperatorHistory.protectedRun (positive sc) sound held (xs.map (enforce sc))
  have policy : ∀ a ∈ guarded sc (initial l) xs, Precise sc a := by
    apply restrict
    intro a hit
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hit
    exact enforced _ u
  exact ⟨lastHeld,lastSound,supply,safeRun safe (by intro i x seen; cases seen) policy⟩

end SoraSwap.CodeOperatorScale

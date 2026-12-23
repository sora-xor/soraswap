/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Delegation
import NativeC10Approval

/-!
Optional per-key grant enforcement for a delegated caller. Replay
each effect against its own entry world. The flexible mode preserves
the native handler's authorization alternatives.
-/
namespace SoraSwap.NativeC10GrantCheck
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Delegation (Exact)
open NativeC10Handlers (Handled)
open NativeC10Routing (Domains dispatch rules usable actor)
open NativeProgram (Store Call Step perform)
open NativeDirect (Row)
open NativeScale (Layout)
open NativeWallet (paid)
open CodeC10HostQueue (Effect)

def source : LedgerEvent → Option AssetKey
  | .move k _ _ | .burn k _ => some k
  | _ => none

def needs (caller : AccountId) (event : LedgerEvent) :=
  (source event).any fun k => decide (0 < paid k event ∧ k.account = caller)

def permits (strict : Bool) (caller : AccountId) (w : Store) (who : AccountId) (e : LedgerEvent) :=
  if strict && needs caller e then (source e).any fun k => Exact w who k e else true

variable {w u v : Store} {k : AssetKey} {strict : Bool} {caller who : AccountId} {op : LedgerEvent}

theorem identifies (charged : 0 < paid k op) : source op = some k := by
  cases op <;> simp only [paid] at charged
  all_goals try contradiction
  all_goals split at charged <;> first | contradiction | (subst k; rfl)

theorem checked : permits strict caller w who op = true ↔
    ∀ k, 0 < paid k op → k.account = caller → strict = true → Exact w who k op = true := by
  constructor
  · intro pass key positive same on
    simpa [permits,needs,identifies positive,same,positive,on] using pass
  · intro bound
    unfold permits
    split
    · rename_i hit
      obtain ⟨on,needed⟩ := Bool.and_eq_true_iff.mp hit
      simp only [needs,Option.any_eq_true,decide_eq_true_eq] at needed
      obtain ⟨key,entry,positive,same⟩ := needed
      rw [entry,Option.any_some]
      exact bound key positive same on
    · rfl

variable {n : Nat}

def check (strict : Bool) (caller : AccountId) (m : Layout n) (d : Domains) :
    Store → List (Effect n) → Bool
  | _,[] => true
  | w,e :: es =>
    match dispatch m d e, NativeC10Host.event m e.instruction with
    | some c, some event =>
      permits strict caller w (actor e) event &&
        (perform w c).toOption.any fun next => check strict caller m d next es
    | _,_ => false

variable {m : Layout n} {d : Domains} {es : List (Effect n)} {e : Effect n}
  {cs : List Call} {rs : List Row} {c : Call} {r : Row}

theorem head (hit : dispatch m d e = some c) (active : usable m (rules w) e.instruction)
    (step : Step w c r u) :
    check strict caller m d w (e :: es) = true ↔
      permits strict caller w r.actor r.segment.operation = true ∧
      check strict caller m d u es = true := by
  have same := step.actor.trans (NativeC10Routing.properties hit).1
  simp [check,hit,NativeC10Routing.principal hit active step,same,step.ok,Except.toOption]

def Positions (strict : Bool) (caller : AccountId) (m : Layout n) (d : Domains)
    (w : Store) (es : List (Effect n)) (cs : List Call) (rs : List Row) :=
  ∀ j : Nat, ∀ e, es[j]? = some e → ∃ x y c r,
    cs[j]? = some c ∧ rs[j]? = some r ∧ NativeProgram.run w (cs.take j) = .ok x ∧
    dispatch m d e = some c ∧ usable m (rules x) e.instruction ∧ Step x c r y ∧
    permits strict caller x r.actor r.segment.operation = true

theorem positions (h : Handled m d w es cs rs v) (ok : check strict caller m d w es = true) :
    Positions strict caller m d w es cs rs := by
  induction h with
  | done => intro j effect hit; simp at hit
  | @cons w u v e c r rest calls rows hit active step _ ih =>
    obtain ⟨permit,good⟩ := (head hit active step).mp ok
    intro j effect found
    cases j with
    | zero =>
      simp at found
      subst effect
      exact ⟨w,u,c,r,rfl,rfl,rfl,hit,active,step,permit⟩
    | succ j =>
      obtain ⟨x,y,next,row,callAt,rowAt,early,dispatchAt,more⟩ := ih good j effect found
      exact ⟨x,y,next,row,callAt,rowAt,by simp [NativeProgram.run,step.ok,early],dispatchAt,more⟩

theorem flexible (h : Handled m d w es cs rs v) : check false caller m d w es = true := by
  induction h with
  | done => rfl
  | cons hit active step _ ih => exact (head hit active step).mpr ⟨rfl,ih⟩

/-- A strict check on an otherwise successful handler run cannot fail for
an empty grant list unrelated to the debit. It identifies a particular
positive debit, exact state and missing scoped grant. -/
theorem missing (h : Handled m d w es cs rs v) :
    check true caller m d w es = false ↔ ∃ j : Nat, ∃ r x k, rs[j]? = some r ∧
      NativeProgram.run w (cs.take j) = .ok x ∧ 0 < paid k r.segment.operation ∧
      k.account = caller ∧ Exact x r.actor k r.segment.operation = false := by
  constructor
  · intro fail
    induction h with
    | done => contradiction
    | @cons w u v e c r es cs rs hit active step _ ih =>
      by_cases pass : permits true caller w r.actor r.segment.operation = true
      · have failed : check true caller m d u es = false := by
          apply Bool.eq_false_iff.mpr
          intro ok
          exact Bool.false_ne_true (fail.symm.trans ((head hit active step).mpr ⟨pass,ok⟩))
        obtain ⟨j,next,x,key,item,prior,rest⟩ := ih failed
        exact ⟨j+1,next,x,key,item,by simp [NativeProgram.run,step.ok,prior],rest⟩
      · apply Classical.byContradiction
        intro no
        apply pass
        apply checked.mpr
        intro key debit same _
        cases eq : Exact w r.actor key r.segment.operation with
        | true => rfl
        | false => exact (no ⟨0,r,w,key,rfl,rfl,debit,same,eq⟩).elim
  · rintro ⟨j,r,x,key,item,prior,debit,same,no⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    have length := congrArg List.length h.exact.2.2.1
    simp only [List.length_map] at length
    have lt : j < es.length := by
      rw [← length]
      exact List.getElem?_eq_some_iff.mp item |>.choose
    obtain ⟨_,_,_,_,_,rowAt,priorAt,_,_,_,pass⟩ := positions h ok j es[j] (List.getElem?_eq_getElem lt)
    cases Option.some.inj (rowAt.symm.trans item)
    rw [prior] at priorAt
    cases priorAt
    exact Bool.false_ne_true (no.symm.trans (checked.mp pass key debit same rfl))

end SoraSwap.NativeC10GrantCheck

/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Routing

/-!
Ordered dispatch of a contiguous principal suffix. The global routing
condition is separate from the handler's own success. A routed call to
a restricted definition can target a different balance partition.
-/
namespace SoraSwap.NativeC10Handlers
open NativeC10Routing
open CodeC10HostQueue (Effect)
open NativeScale (Layout)
open NativeDirect (Row segments)
open NativeProgram (Store Call Step Executes)
open NativeC10Host (event translate)
open Native.Principal (Authorized Privileged)

variable {n : Nat}
def calls (m : Layout n) (domains : Domains) (es : List (Effect n)) :=
  es.mapM (dispatch m domains)

def apply (m : Layout n) (domains : Domains) (w : Store) (es : List (Effect n)) :=
  (calls m domains es).bind fun cs => (NativeProgram.run w cs).toOption

def ready (m : Layout n) : Policy → List (Effect n) → Prop
  | _, [] => True
  | policy, e :: es => usable m policy e.instruction ∧ ready m (update m policy e.instruction) es

inductive Handled (m : Layout n) (domains : Domains) :
    Store → List (Effect n) → List Call → List Row → Store → Prop
  | done (w) : Handled m domains w [] [] [] w
  | cons {w u v e c r es cs rs}
      (hit : dispatch m domains e = some c)
      (scope : usable m (rules w) e.instruction)
      (first : Step w c r u)
      (tail : Handled m domains u es cs rs v) :
      Handled m domains w (e::es) (c::cs) (r::rs) v

variable {m : Layout n} {domains : Domains} {es : List (Effect n)} {e : Effect n}
  {w v : Store} {cs : List Call} {rs : List Row}

theorem produce (ok : Executes w cs rs v) (found : calls m domains es = some cs)
    (policy : ready m (rules w) es) : Handled m domains w es cs rs v := by
  induction ok generalizing es with
  | empty =>
    cases es with
    | nil => exact .done _
    | cons => simp [calls,List.mapM_cons,Option.bind_eq_some_iff] at found
  | cons first _ ih =>
    cases es with
    | nil => cases found
    | cons e es =>
      simp [calls,List.mapM_cons,Option.bind_eq_some_iff] at found
      obtain ⟨hit,more⟩ := found
      obtain ⟨scope,later⟩ := policy
      rw [← (properties hit).2.2 first.ok] at later
      exact .cons hit scope first (ih more later)

theorem applied (start : w.consistent) (endState : apply m domains w es = some v)
    (policy : ready m (rules w) es) :
    ∃ cs rs, Handled m domains w es cs rs v := by
  obtain ⟨cs,found,ok⟩ := Option.bind_eq_some_iff.mp endState
  cases run : NativeProgram.run w cs with
  | error err => rw [run] at ok; contradiction
  | ok u =>
    rw [run] at ok
    cases ok
    obtain ⟨rows,execution⟩ := NativeProgram.project start run
    exact ⟨cs,rows,produce execution found policy⟩

theorem Handled.executed (h : Handled m domains w es cs rs v) : Executes w cs rs v := by
  induction h with
  | done => exact .empty _
  | cons _ _ first _ ih => exact .cons first ih

theorem Handled.exact (h : Handled m domains w es cs rs v) :
    calls m domains es = some cs ∧ cs.all Call.standard = true ∧
    rs.map Row.actor = es.map actor ∧
    translate m es = some (NativeEffects.principal (segments rs)) := by
  induction h with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons hit policy first _ ih =>
    obtain ⟨input,sale,actors,rows⟩ := ih
    obtain ⟨sender,word,_⟩ := properties hit
    unfold calls at input
    unfold translate at rows
    refine ⟨?_,?_,?_,?_⟩
    · simp [calls,List.mapM_cons,hit,input]
    · simp [word,sale]
    · rw [List.map_cons,List.map_cons,actors,first.actor,sender]
    · simp only [translate,List.mapM_cons,NativeC10Routing.principal hit policy first,rows]
      rfl

theorem Handled.boundary (h : Handled m domains w es cs rs v)
    {left right} (split : es = left ++ right) :
    ∃ mid pre post before after, cs = pre ++ post ∧ rs = before ++ after ∧
      Handled m domains w left pre before mid ∧ Handled m domains mid right post after v := by
  subst es
  induction left generalizing w cs rs with
  | nil => exact ⟨w,[],cs,[],rs,rfl,rfl,.done _,h⟩
  | cons e left ih =>
    cases h with
    | cons hit policy first tail =>
      obtain ⟨mid,pre,post,before,after,rfl,rfl,l,r⟩ := ih tail
      exact ⟨mid,_ :: pre,post,_ :: before,after,rfl,rfl,.cons hit policy first l,r⟩

/-- Identify an occurrence by its entire prefix and suffix. This also
distinguishes two identical effects stamped by the same authority. -/
theorem Handled.position (h : Handled m domains w es cs rs v)
    {left right} (split : es = left ++ e :: right) :
    ∃ x y pre c post before row after, cs = pre ++ c :: post ∧ rs = before ++ row :: after ∧
      Handled m domains w left pre before x ∧ Handled m domains y right post after v ∧
      dispatch m domains e = some c ∧ Step x c row y ∧ row.actor = actor e ∧
      event m e.instruction = some row.segment.operation ∧
      (∀ k, 0 < NativeWallet.paid k row.segment.operation →
        ∃ request burn, let charge : Native.Principal.Charge :=
          ⟨x.numeric,actor e,request,NativeWallet.paid k row.segment.operation,burn⟩
        Authorized k charge ∧ Privileged k charge) := by
  obtain ⟨x,pre,_,before,_,rfl,rfl,early,late⟩ := h.boundary split
  cases late with
  | cons hit policy first tail =>
    have sender := (properties hit).1
    refine ⟨x,_,pre,_,_,before,_,_,rfl,rfl,early,tail,hit,first,
      first.actor.trans sender,NativeC10Routing.principal hit policy first,?_⟩
    intro k paid
    rw [← sender]
    exact NativePolicy.charge first paid

theorem Handled.installed (h : Handled m domains w es cs rs v)
    {left right} {a : Ledger.Asset} {home : String} (split : es = left ++ e :: right)
    (created : e.instruction = .register a home) :
    ∃ x y pre c post before row after, cs = pre ++ c :: post ∧ rs = before ++ row :: after ∧
      Handled m domains w left pre before x ∧ Step x c row y ∧ Handled m domains y right post after v ∧
      x.numeric.ledger.spec (m.id a) = none ∧ y.numeric.ledger.spec (m.id a) = some ⟨some 28⟩ ∧
      y.numeric.fam.mintability (m.id a) = .once ∧
      NativeProgram.mints (m.id a) after ≤ 1 ∧
      (NativeProgram.mints (m.id a) after = 1 → v.numeric.fam.mintability (m.id a) = .never) := by
  obtain ⟨x,y,pre,c,post,before,row,after,order,cut,early,late,hit,step,_,main,_⟩ := h.position split
  rw [created,event] at main
  have eq := (Option.some.inj main).symm
  obtain ⟨absent,present⟩ := step.fresh _ _ eq
  exact ⟨x,y,pre,c,post,before,row,after,order,cut,early,step,late,absent,present,step.once (properties hit).2.1 eq,
    h.executed.one_use h.exact.2.1 cut eq⟩

end SoraSwap.NativeC10Handlers

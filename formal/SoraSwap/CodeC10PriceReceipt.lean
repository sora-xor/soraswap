/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PriceReplay
import SoraSwap.CodeC10PrincipalLedger

/-! Bound actual queue charges in payment order. Each payment uses
the quote at the corresponding guest service cut. -/
namespace SoraSwap.CodeC10PriceReceipt
open CodeC10PriceReplay (Paid run spent host)
open CodeC10PricePlan (Plan entries dispatch returning overhead make)
open CodeC10PriceDebit (Payment Reading scall)
open CodeC10PriceSchedule (fee production meter)
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalValue (Context)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestJournal (windows)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestIsolation (Same Children)
open CodeC10GuestQueue (Settings Window)
open CodeC10HostQueue (Pricing issued State)
open CodeC10HostFrame (Request)
open CodeC10ChildTree (Env)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace Bill returns)
open CodeC10ReturnGas (maximum)
open CodeC10GuestDirect (emitted effect)
open CodeC10GuestLedger (Receipt Sound)
open CodePolicy (number)
open AssetTrace (kind)

variable {n : Nat}

def verify (c : Context n) (env : Env) (fuel : Nat) (j : Invocation) (ts : List Tree)
    (cs : List Hint) (ss : List Trace) (bs : List Bill) (ms : List Reading) := do
  guard (j.ctx.gas ≤ maximum)
  let plan ← make env fuel j ts cs ss bs
  let (payments,[]) ← run c plan j.ctx.gas 0 ms | none
  return payments

def cost (gas : List Nat) (ss : List Trace) (bs : List Bill) :=
  gas.sum + scall * gas.length + (ss.map overhead).sum + (bs.map returns).sum

structure Certified (c : Context n) (fuel : Nat) (j : Invocation) (ts : List Tree)
    (ss : List Trace) (bs : List Bill) (ms : List Reading) (ps : List Payment)
    (ws : List Window) : Prop where
  limit : j.ctx.gas ≤ maximum
  plan : ∃ p, CodeC10PrincipalTree.collect fuel j ts = some (entries p) ∧
    (entries p).map Visit.window = ws ∧
    dispatch p = (ss.map overhead).sum ∧ returning p = (bs.map returns).sum ∧
    Paid c p j.ctx.gas 0 ms ps
  count : ms.length = ws.length ∧ ps.length = ws.length
  order : host ps = (ws.map Window.id).map fee
  bound : cost (host ps) ss bs ≤ j.ctx.gas

variable {env : Env} {c : Context n} {fuel : Nat} {j k : Invocation} {ts us : List Tree}
    {cs : List Hint} {ss : List Trace} {bs : List Bill} {ms : List Reading}
    {ps : List Payment} {p : Plan} {before last : Nat} {vs : List Principal}
    {ws : List Window} {ds : List (Settings n)} {rs : List (Request n)}
    {fees : Pricing n} {s : State n} {bank : Ledger.State n} {out : Receipt n}

theorem ordered (ok : Paid c p before last ms ps) :
    ms.length = (entries p).length ∧ ps.length = (entries p).length ∧
    host ps = (((entries p).map Visit.window).map Window.id).map fee := by
  induction ok with
  | done => exact ⟨rfl,rfl,rfl⟩
  | write valid _ _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := valid
    unfold host at *
    simp only [entries,List.length_cons,ih.1,ih.2.1,List.map_cons,eq.2.1,ih.2.2]
    exact ⟨trivial,trivial,trivial⟩
  | call _ _ _ _ _ left right =>
    unfold host at *
    simp only [entries,List.length_append,List.map_append,left.1,left.2.1,left.2.2,
      right.1,right.2.1,right.2.2]
    exact ⟨trivial,trivial,trivial⟩

theorem certified (closed : Closed env.files env.bundle env.table j ts vs)
    (ok : verify c env fuel j ts cs ss bs ms = some ps) :
    Certified c fuel j ts ss bs ms ps (windows vs) := by
  obtain ⟨_,limit,more⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at limit
  obtain ⟨plan,got,more'⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨payments,extra⟩,paid,h⟩ := Option.bind_eq_some_iff.mp more'
  cases extra with
  | cons => contradiction
  | nil =>
    cases Option.some.inj h
    obtain ⟨events,calls,charges,sound⟩ := CodeC10PricePlan.made got
    obtain ⟨order,_⟩ := CodeC10PrincipalTree.ordered closed events
    obtain ⟨used,eq,valid⟩ := CodeC10PriceReplay.paid sound paid
    rw [List.append_nil] at eq
    subst used
    obtain ⟨len,count,seq⟩ := ordered valid
    rw [order] at seq
    have size := congrArg List.length order
    rw [List.length_map] at size
    refine ⟨limit,⟨_,events,order,calls,charges,valid⟩,⟨len.trans size,count.trans size⟩,seq,?_⟩
    have combined := CodeC10PriceReplay.bound valid
    rw [CodeC10PriceReplay.exact,calls,charges,Nat.add_zero] at combined
    simpa only [cost,host,List.length_map] using combined

theorem priced (len : ds.length = rs.length) :
    (emitted ds rs).mapM (fun e => meter e.instruction) =
      some ((rs.map (fun r => number (kind r.op.action))).map fee) := by
  induction ds generalizing rs with
  | nil => cases rs with
    | nil => rfl
    | cons => contradiction
  | cons d ds ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have one : meter (effect d r).instruction = some (fee (number (kind r.op.action))) := by
        rcases r with ⟨⟨coin,op⟩,dom,space⟩
        cases op <;> rfl
      have next := ih (Nat.succ.inj len)
      change (effect d r :: emitted ds rs).mapM _ = _
      simp only [List.mapM_cons,one,next,List.map_cons]
      rfl

theorem joined (ok : Certified c fuel j ts ss bs ms ps ws)
    (settled : Sound s bank (production fees) ws ds out) :
    host ps = out.charges ∧ cost out.charges ss bs ≤ j.ctx.gas := by
  have len := settled.count.2.1.trans settled.count.1.symm
  have charge : host ps = out.charges := by
    rw [ok.order,settled.ids]
    exact Option.some.inj ((priced len).symm.trans settled.prices)
  exact ⟨charge,charge ▸ ok.bound⟩

theorem isolated (same : Same j k) (sub : Children ts us) :
    verify c env fuel j ts cs ss bs ms = verify c env fuel k us cs ss bs ms := by
  have limit : j.ctx.gas = k.ctx.gas := by cases same; rfl
  have result : (make env fuel j ts cs ss bs).map (fun p => run c p k.ctx.gas 0 ms) =
      (make env fuel k us cs ss bs).map (fun p => run c p k.ctx.gas 0 ms) :=
    CodeC10GuestPrivacy.project (CodeC10PricePlan.related same sub)
      (CodeC10PricePlan.related same.symm sub.symm)
      (fun _ _ eq => CodeC10PriceReplay.isolated eq)
  have use {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ) :
      (x.bind fun a => (f a).bind g) = (x.map f).join.bind g := by cases x <;> rfl
  unfold verify
  rw [limit]
  simp only [bind,use,result]

end SoraSwap.CodeC10PriceReceipt

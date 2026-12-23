/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRoutes
import SoraSwap.SiteMachine
import SoraSwap.OptionsPosted

/-!
The two final-result routes use one of two calls to close_position.
The checked book selects the call by series kind. Independently the
reviewed amount rule checks the position kind in the indexed snapshot.
OptionsPosted only accepts nonempty payments. A zero payout in the
contract needs the existing empty-notice boundary.
-/
namespace SoraSwap.OptionBranches
open OptionsPosted
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPath (Code Site Runs Rule)
open PostedHistory (Policy Batch Approved)
open OptionsCustody.Projection (prepare)
open Ledger (Op)

variable {n m p : Nat} {c : Manager n m p} {s z : State n m p} {d : Policy n}
  {b : Batch n} {t : Ticket} {ρ : Resolution n} {expired spread : Bool} {w : List Site}

def method (expired : Bool) : Route := if expired then .expired else .outperformance

def path (expired : Bool) : OptionsExercise.Projection.Route :=
  if expired then .expired else .outperformance

def body (expired : Bool) : Code :=
  if expired then AssetRoutes.«options.factory.settle_expired_position»
  else AssetRoutes.«options.factory.exercise_outperformance_position»

def site (expired spread : Bool) : Site :=
  ⟨["options.factory.move_settlement_asset#0","options.factory.pay_from_custody#0",
    if spread then "options.factory.close_position#0" else "options.factory.close_position#1",
    "options.factory.settle_at_series_result#0",(method expired).name],0,.transfer⟩

def style (spread : Bool) : AmountMarket.Exercise := if spread then .spread else .shout

theorem paths (expired : Bool) (w : List Site) :
    Runs (method expired).name (body expired) w ↔ w = [] ∨ ∃ spread, w = [site expired spread] := by
  have all : SiteMachine.words (method expired).name (body expired) =
      [[site expired true],[],[site expired false]] := by cases expired <;> decide +kernel
  rw [← SiteMachine.words_iff,all]
  simp [Bool.exists_bool]
  grind

theorem bindings (expired spread : Bool) :
    ((AssetBinding.bind AssetBindings.all (site expired spread)).bind AmountLocal.select).any
      (fun hit => decide (hit.2 = .market (.exercise (style spread)))) = true := by
  cases expired <;> cases spread <;> decide +kernel

def recover (c : Manager n m p) (s : State n m p) (t : Ticket) : Option (List Site) := do
  let r ← route t.signature.root
  let k ← key c t
  let pos ← s.cash.book.positions k
  let kind := (s.rounds pos.series).series.kind
  guard (pos.closed = false ∧ (kind = 1 ∨ kind = 2) ∧
    (r = .expired ∨ (r = .outperformance ∧ kind = 2)))
  return [site (decide (r = .expired)) (decide (kind = 2))]

def Exact (c : Manager n m p) (s : State n m p) (t : Ticket) (actor : Fin n)
    (expired : Bool) (ops : List (Op n)) (k : Fin p) (pos : OptionsCustody.Projection.Ticket n m) :=
  let round := s.rounds pos.series
  let sites := [site expired (decide (round.series.kind = 2))]
  PositionId c t k ∧ s.cash.book.positions k = some pos ∧ pos.closed = false ∧
  Valid c round ∧ c.assetOps t = true ∧ round.series.expiry ≤ c.now t ∧
  (expired = false → pos.buyer = actor ∧ round.series.kind = 2) ∧
  recover c s t = some sites ∧ Runs (method expired).name (body expired) sites ∧
  ∃ f msg, c.feed k = some f ∧ Current c round f ∧ round.result = some msg ∧
    OptionsExercise.Published round.terms round.previous (c.now t) f.log msg ∧
    let payout := min (quoted round pos f msg) pos.locked
    0 < payout ∧ pos.buyer ≠ c.config.factory ∧
      ops = [⟨c.config.asset,.transfer c.config.factory pos.buyer payout⟩]

theorem posted (initial : Ready c s) (root : b.name = (method expired).name)
    (ok : step d c s b = some z) :
    ∃ a actor k pos, Approved d b a ∧ a.ticket.address = c.address ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Exact c s a.ticket actor expired b.ops k pos := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,name,_⟩ := PostedHistory.lookup_iff.mp look
  simp only [root,named,Option.bind_eq_bind,Option.bind_some] at rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨k,found,rfl⟩ : ∃ k, key c a.ticket = some k ∧ i = .exercise k (path expired) := by
    cases expired <;> simp [OptionsPosted.read,method,path,Option.bind_eq_some_iff] at input ⊢ <;> grind
  obtain ⟨⟨_,chosen⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨leg,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,_,clock,positive,apart,ops⟩ := guards
    cases chosen with
    | exercise seen oracle valid agrees funded selected checked same =>
      rename_i pos f msg amount _
      let round := s.rounds pos.series
      let ctx := context c a.ticket actor
      have hist : OptionsExercise.History round.terms round.previous ctx.now f.log f.row := by
        rw [← agrees.2.1,← agrees.2.2.1]
        exact .later f.evidence (Nat.le_trans agrees.1 (Nat.le_trans initial.2 clock))
      obtain ⟨⟨grant,active,rights⟩,published⟩ := OptionsExercise.authorized hist selected
      have terms : round.series.expiry ≤ c.now a.ticket ∧ round.result = some msg ∧
          (expired = false → pos.buyer = actor ∧ round.series.kind = 2) := by
        rw [← agrees.2.2.2.2.2]
        cases expired
        · obtain ⟨owner,kind,time,packet,_⟩ := rights
          refine ⟨time,packet,fun _ => ⟨owner,?_⟩⟩
          rcases valid.2.2.1 with h|h
          · simp [Round.terms,OptionsLifecycle.terms,round,h] at kind
          exact h
        exact ⟨rights.1,rights.2.1,by intro h; contradiction⟩
      refine ⟨a,actor,k,pos,PostedHistory.lookup_iff.mp look,addr,who,position_id found,seen,active,
        valid,grant,terms.1,terms.2.2,?_,(paths ..).mpr (.inr ⟨_,rfl⟩),
        f,msg,oracle,agrees,terms.2.1,published,?_⟩
      · have kind := valid.2.2.1
        have branch := terms.2.2
        cases expired <;> simp [recover,name,root,named,found,seen,active,kind,method,guard] <;> grind
      simp only [prepare,seen,Option.bind_some] at prep
      split at prep
      · cases prep
        exact ⟨positive,apart,ops⟩
      contradiction
  contradiction

def observed (ρ : Resolution n) (t : Ticket) : Option Int := do
  let some (.integer id) := MapRead.argument t "position_id" | none
  let some (.integer kind) ← ρ.storage.amountAt t t.address "OptFactoryPositionKind" (.integer id) 0 | none
  return kind

theorem kindRead {u : AmountFormula.Inputs} {id : Int} {tick lock q : Nat}
    (ok : AmountMarket.desire u (.integer id) (style spread) tick lock = some q) :
    u.cell "OptFactoryPositionKind" (.integer id) =
      some (some (.integer (if spread then 2 else 1))) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨kind,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  have val : kind = if spread then 2 else 1 := by
    cases spread <;> simp [style] at rest ⊢ <;> exact rest.1
  rcases AmountArithmetic.number_iff.mp read with h|⟨_,bad⟩
  · cases spread <;> simp_all
  cases spread <;> simp_all

theorem aligned {o : Op n} (run : Runs (method expired).name (body expired) w)
    (ok : AssetAlignment.align AssetBindings.all ρ t w [o] = true) :
    ∃ spread, w = [site expired spread] ∧ observed ρ t = some (if spread then 2 else 1) := by
  have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rcases (paths ..).mp run with rfl|⟨spread,rfl⟩
  · contradiction
  refine ⟨spread,rfl,?_⟩
  have head := (Bool.and_eq_true_iff.mp pair).1
  rw [Option.any_eq_true] at head
  obtain ⟨b,bound,checks⟩ := head
  have chosen := bindings expired spread
  simp only [bound,Option.bind_some,Option.any_eq_true,decide_eq_true_eq] at chosen
  obtain ⟨⟨f,r⟩,selected,rfl⟩ := chosen
  have price := AmountBinding.check_iff.mp (Bool.and_eq_true_iff.mp checks).2
  have value := (AmountLocal.evaluated (price.product f _ selected)).2.2.1
  simp only [AmountLocal.compute,AmountMarket.compute] at value
  split at value
  · obtain ⟨id,_,_,arg,_,desire,_⟩ := AmountMarket.exercise_spec value
    have seen := kindRead desire
    simp only [AmountFormula.inputs] at arg seen
    simp [observed,arg,seen]
  contradiction

theorem unique {o : Op n} {other : List Site}
    (left : Runs (method expired).name (body expired) w)
    (right : Runs (method expired).name (body expired) other)
    (one : AssetAlignment.align AssetBindings.all ρ t w [o] = true)
    (two : AssetAlignment.align AssetBindings.all ρ t other [o] = true) : w = other := by
  obtain ⟨x,rfl,a⟩ := aligned left one
  obtain ⟨y,rfl,b⟩ := aligned right two
  have same := a.symm.trans b
  cases x <;> cases y <;> first | rfl | simp at same

/-- A faithful position-kind observation connects the originally reviewed
    site to the selection made from the checked series. -/
theorem recovery {table : List Rule} {sites : Ticket → List Site}
    (initial : Ready c s) (root : b.name = (method expired).name) (ok : step d c s b = some z)
    (generated : ∀ rule ∈ table, rule.entry.name = b.name → rule.body = body expired)
    (pass : d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table AssetBindings.all sites) = true) :
    ∃ a actor k pos, Approved d b a ∧ Exact c s a.ticket actor expired b.ops k pos ∧
      (observed d.resolve a.ticket = some ((s.rounds pos.series).series.kind : Int) →
        recover c s a.ticket = some (sites a.ticket)) := by
  obtain ⟨a,actor,k,pos,approved,_,_,desc⟩ := posted initial root ok
  refine ⟨a,actor,k,pos,approved,desc,?_⟩
  intro faithful
  obtain ⟨_,_,_,name,issued⟩ := approved
  obtain ⟨⟨rule,mem,entry,run⟩,agree⟩ := AssetAlignment.checked pass issued
  rw [generated rule mem (entry.trans name),entry,name,root] at run
  obtain ⟨_,_,_,_,_,_,_,chosen,_,_,_,_,_,_,_,_,_,paid⟩ := desc
  rw [paid] at agree
  obtain ⟨spread,siteEq,read⟩ := aligned run agree
  have kind := Option.some.inj (faithful.symm.trans read)
  have flag : decide ((s.rounds pos.series).series.kind = 2) = spread := by
    cases spread <;> simp at kind ⊢ <;> omega
  rw [chosen,flag,siteEq]

end SoraSwap.OptionBranches

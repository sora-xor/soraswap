/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsFinish
import SoraSwap.OptionsPostedExamples

/-!
Two live shout positions share a final result and retain distinct peaks.
A separate outperformance series has already visited expiry. These are
synthetic custody and oracle calls with no signer or network inputs.
-/
namespace SoraSwap.OptionsFinishExamples

open OptionsPostedExamples (base origin backed unit)
open PostedExamples (allow)
open OptionsPosted (Round Manager Feed Current)
open OptionsCustody.Projection (Factory Call empty execute put Ticket)
open OptionsCustody (Sound preserves)
open OptionsMark (Mark)
open OptionsStream (Frame)
open OptionsFinish (Final update)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def manager : Manager 3 2 3 where
  address := base.address
  config := base.config
  scale := base.scale
  series id := if h : 1 ≤ id ∧ id ≤ 2 then some ⟨id.toNat - 1,by omega⟩ else none
  seriesId j := j.val + 1
  seriesInverse := by
    intro id j seen
    split at seen
    · cases seen; dsimp; omega
    · contradiction
  position id := if h : 1 ≤ id ∧ id ≤ 3 then some ⟨id - 1,by omega⟩ else none
  positionId k := k.val + 1
  positionInverse := by
    intro id k seen
    split at seen
    · cases seen; dsimp; omega
    · contradiction
  opening := 3
  now := fun _ => 11
  admin := base.admin
  assetOps := base.assetOps
  withdrawalOnly := false
  safeMode := false
  backlog := 0
  cap := 2
  oracle := base.oracle
  stale := base.stale
  feed := fun _ => none

def shout : Round :=
  ⟨⟨1,1,10,16 * unit,2500,10_000,unit,⟨8000,6000,9500,1000⟩,false⟩,10_000,-1,-1,none⟩
def spread : Round :=
  ⟨⟨2,2,3,8 * unit,2500,10_000,unit,⟨8000,6000,9500,1000⟩,false⟩,10_000,-1,-1,none⟩

def q := 4 * unit
def move (s : Factory 3 2 3) (op : Call (n := 3) 2 3) := execute base.config allow s 0 op

def first := (move (empty origin 2 3) (.fund 0 (2 * q))).get rfl
def funded := (move first (.fund 1 q)).get rfl
def one := (move funded (.buy 0 0 q unit q)).get rfl
def two := (move one (.buy 0 1 q unit q)).get rfl
def bought := (move two (.buy 1 2 q unit q)).get rfl

theorem backed_positions : Sound base.config bought ∧ bought.book.reserved = 12 * unit ∧
    bought.book.free = 3 * unit ∧ bought.book.premiums = 3 * unit ∧
    bought.ledger.supply = origin.supply := by
  have keep {s : Factory 3 2 3} (safe : Sound base.config s) (op : Call (n := 3) 2 3)
      (ok : (move s op).isSome = true) :
      Sound base.config ((move s op).get ok) ∧ ((move s op).get ok).ledger.supply = s.ledger.supply := by
    have next := preserves (auth := allow) (who := 0) (input := op) safe (Option.some_get ok).symm
    exact ⟨next.1,next.2.1⟩
  have a := keep (OptionsCustody.started base.config 2 3 backed) (.fund 0 (2 * q)) rfl
  have b := keep a.1 (.fund 1 q) rfl
  have c := keep b.1 (.buy 0 0 q unit q) rfl
  have d := keep c.1 (.buy 0 1 q unit q) rfl
  have e := keep d.1 (.buy 1 2 q unit q) rfl
  exact ⟨e.1,rfl,rfl,rfl,e.2.trans (d.2.trans (c.2.trans (b.2.trans a.2)))⟩

def opening : Frame 3 2 3 :=
  ⟨manager,⟨bought,3,4,fun j => if j = 0 then shout else spread⟩⟩

def high : Mark 3 := ⟨0,15_000,3,1,3⟩
def low : Mark 3 := ⟨1,11_000,4,2,4⟩
def firstMark : Frame 3 2 3 :=
  ⟨(OptionsMark.update manager opening.book high).get rfl,opening.book⟩
def marked : Frame 3 2 3 :=
  ⟨(OptionsMark.update firstMark.manager firstMark.book low).get rfl,{firstMark.book with slot := 4}⟩

def shared : Final 2 := ⟨0,.shout 12_500,10,3,10⟩
def other : Final 2 := ⟨1,.outperformance 1 1 3000 500,11,4,11⟩
def settled := (update marked shared).get rfl
def finished := (update settled other).get rfl

theorem publication :
    OptionsMark.update manager opening.book high = some firstMark.manager ∧
    OptionsMark.update firstMark.manager firstMark.book low = some marked.manager ∧
    update marked shared = some settled ∧ update settled other = some finished := by
  exact ⟨(Option.some_get rfl).symm,(Option.some_get rfl).symm,
    (Option.some_get rfl).symm,(Option.some_get rfl).symm⟩

theorem independent :
    settled.book.rounds 1 = spread ∧ settled.manager.feed 2 = none ∧
    finished.book.rounds 0 = settled.book.rounds 0 ∧
    finished.manager.feed 0 = settled.manager.feed 0 ∧
    finished.manager.feed 1 = settled.manager.feed 1 ∧
    finished.book.cash = bought ∧ finished.book.next = 4 := by
  obtain ⟨_,_,left,right⟩ := publication
  exact ⟨OptionsFinish.other left (by decide),OptionsFinish.unchanged left rfl,
    OptionsFinish.other right (by decide),OptionsFinish.unchanged right rfl,
    OptionsFinish.unchanged right rfl,rfl,rfl⟩

def row (k : Fin 3) := (finished.manager.feed k).map Feed.row

theorem rows :
    row 0 = some ⟨3,10,some shared.packet,some high.packet,15_000⟩ ∧
    row 1 = some ⟨3,10,some shared.packet,some low.packet,11_000⟩ ∧
    row 2 = some ⟨3,11,some other.packet,none,0⟩ ∧
    (settled.book.rounds 1).series.status = 2 ∧ (finished.book.rounds 1).series.status = 3 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem current (k : Fin 3) :
    ∃ pos f, bought.book.positions k = some pos ∧ finished.manager.feed k = some f ∧
      Current finished.manager (finished.book.rounds pos.series) f := by
  have keys : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases keys with rfl | rfl | rfl
  all_goals
    refine ⟨_,_,(Option.some_get rfl).symm,(Option.some_get rfl).symm,?_⟩
    decide +kernel

/-- Invoke the checked expired settlement on the shared round result
    and each ticket's own retained peak. -/
def claim (s : Factory 3 2 3) (k : Fin 3) : Option (Factory 3 2 3) := do
  let pos ← s.book.positions k
  let f ← finished.manager.feed k
  let w := finished.book.rounds pos.series
  OptionsSettlement.Projection.settle base.config allow s k w.terms
    ⟨0,manager.oracle,false,true,finished.book.slot,manager.stale⟩ f.row .expired

def firstPaid := (claim bought 0).get rfl
def secondPaid := (claim firstPaid 1).get rfl
def paid := (claim secondPaid 2).get rfl

theorem payments :
    claim bought 0 = some firstPaid ∧ claim firstPaid 1 = some secondPaid ∧
    claim secondPaid 2 = some paid ∧
    (paid.book.positions 0).map Ticket.paid = some (2 * unit) ∧
    (paid.book.positions 1).map Ticket.paid = some unit ∧
    (paid.book.positions 2).map Ticket.paid = some unit ∧
    paid.book.reserved = 0 ∧ paid.book.settled = 4 * unit ∧ paid.book.free = 11 * unit ∧
    paid.ledger.balance 10 0 = 13 * unit ∧ paid.ledger.balance 10 1 = 11 * unit ∧
    claim paid 0 = none ∧ claim paid 1 = none ∧ claim paid 2 = none := by
  exact ⟨(Option.some_get rfl).symm,(Option.some_get rfl).symm,(Option.some_get rfl).symm,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem conserved : Sound base.config paid ∧ paid.ledger.supply = origin.supply := by
  have first : move bought (.close 0 (2 * unit)) = some firstPaid := rfl
  have second : move firstPaid (.close 1 unit) = some secondPaid := rfl
  have third : move secondPaid (.close 2 unit) = some paid := rfl
  have a := preserves backed_positions.1 first
  have b := preserves a.1 second
  have c := preserves b.1 third
  exact ⟨c.1,c.2.1.trans (b.2.1.trans (a.2.1.trans backed_positions.2.2.2.2))⟩

def replace (u : Frame 3 2 3) (j : Fin 2) (w : Round) : Frame 3 2 3 :=
  {u with book := {u.book with rounds := put u.book.rounds j w}}

def foreignFeed : Feed 3 :=
  ⟨spread.terms,spread.previous,3,[],OptionsExercise.Projection.start spread.previous,.initial 3⟩

theorem wrong_position :
    update {marked with manager :=
      {marked.manager with feed := put marked.manager.feed 1 (some foreignFeed)}} shared = none := by
  rfl

theorem invalid :
    update marked {shared with result := .outperformance 1 1 0 0} = none ∧
    update marked {shared with result := .shout (-1)} = none ∧
    update marked {shared with hash := 0} = none ∧
    update marked {shared with now := 9, slot := 9} = none ∧
    update marked {shared with slot := 11} = none ∧
    update marked {shared with slot := 7} = none ∧
    update settled {other with result := .outperformance 1 1 1_000_001 0} = none ∧
    update settled {other with result := .outperformance 1 1 0 (-1_000_001)} = none ∧
    update (replace settled 1 {spread with series := {spread.series with kind := 3}}) other = none ∧
    update (replace settled 1 {spread with series := {spread.series with status := 0}}) other = none ∧
    update (replace settled 1 {spread with oracleSlot := 8}) other = none ∧
    update (replace settled 1 {spread with previous := 11, oracleSlot := 11}) other = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate :
    update settled shared = none ∧ update finished {other with now := 12, slot := 12} = none := by
  exact ⟨OptionsFinish.no_replay publication.2.2.1 rfl,OptionsFinish.no_replay publication.2.2.2 rfl⟩

end SoraSwap.OptionsFinishExamples

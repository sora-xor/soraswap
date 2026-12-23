/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeBlock
import SoraSwap.LifeCodec
import SoraSwap.LifeOnce

/-! Check a full signed, non-genesis cut. The capture is a private input
from the execution owner. A certified state root alone cannot reveal
interleaved contract transitions or the provisional execution header. -/
namespace SoraSwap.LifeCoverage
open StateRoot (Bytes)
open LifeClock (Capture)
open LifeRun (Row Context run endState issue)
open LifeCodec (endpoint)
open SignerTimeline (Population)
open PurposeContract (Data)
open EffectAudit (batches)
open SignerAudit (inputs)

variable {n : Nat} {pop : Population}

def context (c : Data pop n) (b : Capture) : Context := ⟨c.pin.network,b.header⟩

def grid (c : Data pop n) (b : Capture) :=
  LifeBlock.columns c.r.keys (batches c.s (inputs c.xs)) c.e.source b

def rows (c : Data pop n) (b : Capture) := (grid c b).flatten

def review (c : Data pop n) (b : Capture) :=
  let ctx := context c b
  let log := rows c b
  LifeClock.marked b.header.val && decide (1 < c.pin.height ∧ c.pin.network.length = 32) &&
    endpoint c.e.tables.initial.assets c.e.tokens.initial &&
    endpoint c.e.tables.final.assets c.e.tokens.final &&
    LifeBlock.check c.r.keys c.rules (batches c.s (inputs c.xs)) c.e.source b &&
    run ctx c.e.tokens.initial.image log &&
    LifeInventory.finish ctx c.e.tokens log

structure Verified (c : Data pop n) (b : Capture) : Prop where
  header : LifeClock.marked b.header.val = true
  signed : 1 < c.pin.height
  network : c.pin.network.length = 32
  opening : endpoint c.e.tables.initial.assets c.e.tokens.initial = true
  closing : endpoint c.e.tables.final.assets c.e.tokens.final = true
  clock : LifeBlock.check c.r.keys c.rules (batches c.s (inputs c.xs)) c.e.source b = true
  steps : run (context c b) c.e.tokens.initial.image (rows c b) = true
  exact : endState (context c b) c.e.tokens.initial.image (rows c b) = c.e.tokens.final.image

variable {c : Data pop n} {b : Capture} {key token : Bytes} {l r : List Row} {a : Row} {t : Nat}

theorem checked (ok : review c b = true) : Verified c b := by
  simp only [review,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨header,⟨height,net⟩⟩,old⟩,new⟩,clock⟩,steps⟩,last⟩ := ok
  exact ⟨header,height,net,old,new,clock,steps,LifeInventory.closing steps last⟩

theorem installed (pass : Verified c b) (place : rows c b = l ++ a :: r)
    (change : a.action = .birth t) :
    c.e.tables.initial.assets.image a.key = none ∧ c.e.tokens.initial.image a.key = none ∧
      c.e.tokens.final.image a.key = some (issue (context c b) a t) ∧
      (∃ row, c.e.tables.final.assets.image a.key = some row) ∧
      LifeOnce.births a.key (rows c b) = [(a,t)] := by
  have ok := pass.steps
  have same := pass.exact
  rw [place] at ok same
  obtain ⟨old,_,new⟩ := LifeRun.created ok change
  rw [same] at new
  refine ⟨?_,old,new,?_,by rw [place]; exact LifeOnce.once ok change⟩
  · cases prior : c.e.tables.initial.assets.image a.key with
    | none => rfl
    | some v =>
      obtain ⟨x,seen,_⟩ := (LifeCodec.linked pass.opening a.key).mp ⟨v,prior⟩
      rw [old] at seen; contradiction
  · exact (LifeCodec.linked pass.closing a.key).mpr
      ⟨_,new,LifeCodec.wellFormed pass.closing new⟩

theorem retained (pass : Verified c b) (prior : c.e.tokens.initial.image key = some token) :
    c.e.tokens.final.image key = some token ∧ LifeOnce.births key (rows c b) = [] ∧
    (∃ row, c.e.tables.final.assets.image key = some row) := by
  have last := LifeRun.kept pass.steps prior
  rw [pass.exact] at last
  exact ⟨last,LifeOnce.noneAfter pass.steps prior,(LifeCodec.linked pass.closing key).mpr
    ⟨_,last,LifeCodec.wellFormed pass.closing last⟩⟩

theorem complete (pass : Verified c b) (new : c.e.tokens.initial.image key = none)
    (last : c.e.tokens.final.image key = some token) :
    ∃ l a t r, rows c b = l ++ a :: r ∧ a.key = key ∧ a.action = .birth t ∧
      issue (context c b) a t = token ∧ LifeOnce.births key (rows c b) = [(a,t)] := by
  rw [← pass.exact] at last
  rcases LifeRun.origin pass.steps last with seen | ⟨l,a,t,r,place,k,act,_,eq⟩
  · rw [new] at seen; contradiction
  · subst key
    exact ⟨l,a,t,r,place,rfl,act,eq,(installed pass place act).2.2.2.2⟩

end SoraSwap.LifeCoverage

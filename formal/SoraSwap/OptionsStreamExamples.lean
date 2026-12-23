/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsStream
import SoraSwap.OptionsMarkExamples

/-!
One synthetic stream with a shared policy. The user calls fund a round,
purchase a shout position and settle at the strike after the oracle mark.
The example checks the product run and ledger outcomes. It assumes the
oracle boundary and does not supply transaction captures.
-/
namespace SoraSwap.OptionsStreamExamples

open OptionsPostedExamples (base opened funded bought start origin backed deposit purchase fund buy)
open OptionsZeroExamples (item exercise closed)
open OptionsMarkExamples (first)
open OptionsPosted (Route)
open OptionsNotices (step aligned)
open OptionsStream (Frame Event trace advance run)
open PostedExamples (selected)
open PostedHistory (lookup batch)
open SignerTimeline (Population)
open NoticeTrace (consistent steps notices)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def sc : Ledger.Asset → Nat := fun _ => 0
def manager := {base with now := fun t => if t.signature.root = Route.shout.name then 4 else 2}
def marked := {OptionsZeroExamples.manager with now := manager.now}
def policy := PostedExamples.policy [fund,buy,item]
def opening : Frame 3 1 1 := ⟨manager,opened⟩
def finish : Frame 3 1 1 := ⟨marked,closed⟩

def stream (p : Population) : List (Event p 3 1) :=
  [.user (.invoke deposit true),.user (.invoke purchase true),
   .mark first,.user (.invoke exercise true)]

theorem picked :
    lookup policy (batch deposit) = some fund.approval ∧
    lookup policy (batch purchase) = some buy.approval ∧
    lookup policy (batch exercise) = some item.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _)))⟩

theorem actions :
    step sc manager policy opened (batch deposit) = some funded ∧
    step sc manager policy funded (batch purchase) = some bought ∧
    step sc marked policy start (batch exercise) = some closed ∧
    step sc marked policy closed (batch exercise) = none ∧
    step sc manager policy bought (batch exercise) = none := by
  simp only [step,aligned,OptionsPosted.step,OptionsEmpty.step,picked.1,picked.2.1,picked.2.2,
    Option.bind_eq_bind,Option.bind_some]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  have label : OptionsPosted.route (batch deposit).name = some .fund := OptionsPosted.named .fund
  have arg : OptionsPosted.read manager policy.resolve fund.approval.ticket .fund =
      some (.fund 0 (10 * OptionsPostedExamples.unit)) := rfl
  have who : policy.resolve.account (policy.users fund.approval.ticket.key).account = some 0 := rfl
  simp only [label,who,arg,Option.bind_some]
  rfl

theorem publication (p : Population) :
    advance sc policy ⟨manager,bought⟩ (.mark first : Event p 3 1) = some ⟨marked,start⟩ := by
  have hit : OptionsMark.update manager bought first = some marked :=
    OptionsMarkExamples.install manager.now
  rw [advance,hit]
  rfl

theorem purchased (p : Population) (tail : List (Event p 3 1)) :
    run sc policy opening (.user (.invoke deposit true) :: .user (.invoke purchase true) :: tail) =
      run sc policy ⟨manager,bought⟩ tail := by
  have funding : advance sc policy opening (.user (.invoke deposit true) : Event p 3 1) =
      some ⟨manager,funded⟩ := by rw [advance]; simp only [opening,actions.1,Option.map_some]
  have buying : advance sc policy ⟨manager,funded⟩ (.user (.invoke purchase true) : Event p 3 1) =
      some ⟨manager,bought⟩ := by rw [advance,actions.2.1]; rfl
  simp only [run,funding,buying,Option.bind_some]

theorem continued (p : Population) (tail : List (Event p 3 1)) :
    run sc policy opening (stream p ++ tail) = run sc policy finish tail := by
  have paying : advance sc policy ⟨marked,start⟩ (.user (.invoke exercise true) : Event p 3 1) =
      some finish := by rw [advance,actions.2.2.1]; rfl
  simp only [stream,List.cons_append,List.nil_append,purchased]
  simp only [run,publication,paying,Option.bind_some]

theorem success (p : Population) :
    consistent origin (trace (stream p)) = true ∧ run sc policy opening (stream p) = some finish ∧
    notices (trace (stream p)) = [batch deposit,batch purchase,batch exercise] ∧
    PostedHistory.posted origin (steps (trace (stream p))) = [batch deposit,batch purchase] := by
  exact ⟨rfl,by simpa only [List.append_nil,run] using continued p [],rfl,rfl⟩

theorem initial : OptionsStream.At sc opening opening origin := by
  have safe : LedgerScale.Safe sc origin := by
    refine ⟨backed,fun _ => by unfold sc; decide,?_,?_,?_⟩
    · intro a
      change 10 ^ 28 ∣ if a = 10 then 24 * OptionsPostedExamples.unit else 0
      split <;> decide +kernel
    · intro a i
      change 10 ^ 28 ∣ if a = 10 ∧ i = 0 then 24 * OptionsPostedExamples.unit else 0
      split <;> decide +kernel
    · intro a
      change (if a = 10 then 24 * OptionsPostedExamples.unit else 0) < 2 ^ 511 * 10 ^ 28
      split <;> decide +kernel
  exact OptionsStream.initial (OptionsLifetime.start safe base.config 1 1 (by decide +kernel))
    (by decide +kernel) rfl rfl

theorem result (p : Population) :
    OptionsStream.At sc opening finish (MultiSigner.ledger origin (steps (trace (stream p)))) ∧
    finish.book.cash.book.reserved = 0 ∧ finish.book.cash.book.free = 11 * OptionsPostedExamples.unit ∧
    finish.book.cash.book.settled = 0 ∧ finish.book.next = 2 := by
  exact ⟨OptionsStream.kept initial (success p).1 (success p).2.1,rfl,rfl,rfl,rfl⟩

/-- A second successful empty notice is ledger-consistent but the
    product scan cannot accept it or any continuation of it. -/
theorem replay (p : Population) (tail : List (Event p 3 1)) :
    consistent origin (trace (stream p ++ [.user (.invoke exercise true)])) = true ∧
    run sc policy opening (stream p ++ .user (.invoke exercise true) :: tail) = none := by
  refine ⟨rfl,?_⟩
  rw [continued,run,advance]
  simp only [finish,actions.2.2.2.1,Option.map_none,Option.bind_none]

def missing (p : Population) : List (Event p 3 1) :=
  [.user (.invoke deposit true),.user (.invoke purchase true),.user (.invoke exercise true)]

theorem missing_mark (p : Population) :
    trace (missing p) = trace (stream p) ∧ run sc policy opening (missing p) = none := by
  refine ⟨rfl,?_⟩
  rw [missing,purchased,run,advance]
  simp only [actions.2.2.2.2,Option.map_none,Option.bind_none]

end SoraSwap.OptionsStreamExamples

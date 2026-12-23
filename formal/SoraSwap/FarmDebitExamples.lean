/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmDebit
import SoraSwap.FarmTicketExamples

/-!
One synthetic signed browser stake. Recover the exact debit and the named
position from the wallet change. No directory key here signs for account 2.
-/
namespace SoraSwap.FarmDebitExamples
open FarmTicketExamples
open FarmPostedExamples (manager start staked unit)
open FarmPosted (clean)
open MultiSigner (ledger)
open FarmDebit (Evidence)

theorem decrease :
    start.ledger.balance 10 0 = 6 * unit ∧
    (ledger start.ledger history).balance 10 0 = 4 * unit ∧
    Evidence policy (manager 7) start (clean staked) before purchase 0 10 := by
  refine ⟨rfl,rfl,?_⟩
  apply FarmDebit.charged (FarmPosted.initial _ _) replay timed (fun _ => rfl)
    (back := []) rfl (by decide)
  change 4 * unit < 6 * unit
  decide

theorem recovered :
    ∃ s v a, FarmPosted.Applied policy (manager 7) s purchase v a .stake 0
      (.stake "alpha" (2 * unit)) (2 * unit) ∧
      FarmPrecision.Covered (manager 7).venue (manager 7).origin v ∧
      FarmTicket.Released policy before 0 accepted 0 .stake (.stake "alpha" (2 * unit)) ∧
      FarmCalls.address v.positions "alpha" = some (0,0) := by
  obtain ⟨s,v,a,m,i,req,_,_,app,_,covered,why,_,tag,_,input,source⟩ := decrease.2.2
  change some (0,accepted) = some (a.ticket.key,req) at tag
  obtain ⟨key,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
  rw [← key,decoded] at input
  cases input
  rw [← key] at source
  refine ⟨s,v,a,app,covered,source.resolve_left onlyBrowser,?_⟩
  rcases why with ⟨_,bad,_⟩ | ⟨_,_,key,j,eq,first,last⟩
  · contradiction
  cases eq
  have slot : (0 : Nat) = j := congrArg Prod.snd (Option.some.inj
    (show some ((0 : Fin 3),0) = some (0,j) from last))
  rwa [← slot] at first

theorem other_user (asset : Ledger.Asset) :
    start.ledger.balance asset 2 ≤ (ledger start.ledger history).balance asset 2 := by
  apply FarmDebit.quiet (FarmPosted.initial _ _) replay timed (fun _ => rfl) (by decide)
  intro l x r split k account
  change some (0 : Fin 3) = some 2 at account
  contradiction

end SoraSwap.FarmDebitExamples

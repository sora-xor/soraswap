/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapIntent
import SoraSwap.AssetPermitQuotes

/-! The same signed amount and minimum under two liquidity snapshots.
    Check the actual ordered instructions against each computed quote. -/
namespace SoraSwap.SwapIntentExamples
open SwapIntent
open AssetPermitExamples
open AssetPermitQuotes (pool admit liquidity)
open AssetPermit (Approval)
open AssetInstruction (Instruction)
open AssetSignatures (all)

def large := 3 * 10^28
def small := 19 * 10^27
def amount := 125 * 10^26
def received := 2 * 10^28
def used := 118 * 10^26

def venue (reserve : Nat) (_ : AssetIntent.Ticket) : Venue 3 :=
  ⟨pool reserve,fun b => if b then 10 else 11,by decide,1,2⟩

def accept (reserve : Nat) (a : Approval 3) :=
  review network users all resolve (venue reserve) a

def direct := swap "base" "1.25"
def reduced := swap "base" "1.25"
  [.transfer (.param "input_asset") .authority (.fixed 1) (.quoted used),
   .transfer (.fixed 11) (.fixed 1) .authority (.quoted small)]

def routed (side : String) : Approval 3 :=
  approve "dlmm.dlmm_router" "route_swap"
    [⟨"amount_in",.quantity⟩,⟨"input_is_base",.integer⟩,⟨"min_out",.quantity⟩]
    [("amount_in","1.25"),("input_is_base",side),("min_out","1.9")]
    [.transfer (.fixed 10) .authority (.fixed 2) (.param "amount_in"),
     .transfer (.fixed 10) (.fixed 2) (.fixed 1) (.param "amount_in"),
     .transfer (.fixed 11) (.fixed 1) (.fixed 2) (.quoted received),
     .transfer (.fixed 11) (.fixed 2) .authority (.quoted received)]

theorem reduced_order :
    run reduced = some (IndexedSwap.transfers 10 11 0 1 0 used small) := by
  unfold reduced swap
  rw [instantiate] <;> decide +kernel

theorem routed_order :
    run (routed "1") = some (Flows.route 10 11 0 2 1 amount received) ∧
    run (routed "0") = some (Flows.route 10 11 0 2 1 amount received) := by
  constructor <;> unfold routed <;> rw [instantiate] <;> decide +kernel

private theorem checked (reserve : Nat) {a : Approval 3} {ops : List (Ledger.Op 3)}
    (ok : run a = some ops) :
    accept reserve a = match route a.ticket.signature.root with
      | none => true
      | some r =>
        match price (venue reserve a.ticket) r users resolve a.ticket with
        | some q => decide (instructions (venue reserve a.ticket) r q = ops)
        | none => false := by
  simp only [accept,review,← singleton,ok]
  cases route a.ticket.signature.root with
  | none => rfl
  | some r => dsimp only; cases price (venue reserve a.ticket) r users resolve a.ticket <;> rfl

theorem quotes :
    accept large direct = true ∧ accept small direct = false ∧
    accept large reduced = false ∧ accept small reduced = true ∧
    accept large (routed "1") = true ∧ accept small (routed "1") = false ∧
    accept large (routed "0") = false := by
  unfold direct
  rw [checked _ swap_order,checked _ swap_order,checked _ reduced_order,checked _ reduced_order,
      checked _ routed_order.1,checked _ routed_order.1,checked _ routed_order.2]
  decide +kernel


/-- The router takes and forwards the full input, then returns all output.
    Run the approved list from a funded trader and an initially empty router. -/
theorem routed_payment :
    ∃ q z, Priced (venue large (routed "1").ticket) .router users resolve (routed "1").ticket q ∧
      Ledger.run admit liquidity (Flows.route 10 11 0 2 1 amount received) = some z ∧
      Settlement (venue large (routed "1").ticket) .router q liquidity z ∧
      z.balance 10 0 = 0 ∧ z.balance 11 0 = received ∧
      ∀ c, z.balance c 2 = liquidity.balance c 2 := by
  have ok : [routed "1"].all (review network users all resolve (venue large)) = true :=
    List.all_eq_true.mpr fun _ mem => by
      cases List.mem_singleton.mp mem
      exact quotes.2.2.2.2.1
  have granted := routed_order.1
  unfold run check at granted
  obtain ⟨a,issued⟩ := AssetPermit.permits_iff.mp granted
  have eq := List.mem_singleton.mp issued.record.1
  subst a
  have ran : ∃ z, Ledger.run admit liquidity (Flows.route 10 11 0 2 1 amount received) = some z ∧
      z.balance 10 0 = 0 ∧ z.balance 11 0 = received := ⟨_,rfl,rfl,rfl⟩
  obtain ⟨z,run,spent,paid⟩ := ran
  obtain ⟨q,h,_,settled⟩ := committed (r := .router) ok issued rfl run
  exact ⟨q,z,h,run,settled,spent,paid,settled.unchanged rfl⟩

end SoraSwap.SwapIntentExamples

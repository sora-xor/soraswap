/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmAllowance
import SoraSwap.FarmDebitExamples

/-!
Synthetic model of two retries. Same HTTP delivery, body and wallet.
Only the ledger decision for the second operation differs. This tests
the accounting theorem independently of any host replay policy.
-/
namespace SoraSwap.FarmAllowanceExamples
open FarmTicketExamples
open FarmPostedExamples (venue start staked unit manager opening)
open FarmPosted (clean step)
open FarmAllowance
open BodyBook (Body book)
open MultiSigner (ledger)
open PostedHistory (batch posted scan)
open PostedExamples (allow)

def keyBody : Body := (0,accepted.val.body)
def denied := {purchase with inv := {purchase.inv with auth := fun _ _ => false}}
def refused := history ++ [.invoke denied]
def repeated := history ++ [.invoke purchase]
def twice := FarmCalls.commit venue staked ⟨4,0,allow,.stake "alpha" (2 * unit)⟩

private theorem prices (body : CanonicalRequest.Bytes)
    (addr : BodyCodec.decode body "contract_address" = some (manager 7).address)
    (action : FarmTicket.decode policy 0 body = some (0,.stake,.stake "alpha" (2 * unit))) :
    limit policy (manager 7) 0 10 (0,body) = 2 * unit ∧
    limit policy (manager 7) 0 11 (0,body) = 0 := by
  have who : policy.resolve.account (policy.users 0).account = some 0 := rfl
  simp only [limit,addr,who,action]
  exact ⟨rfl,rfl⟩

private theorem single {xs : List (MultiSigner.Step PermitFunding.people 3)}
    {a q : Nat} (only : book xs = [keyBody]) (price : limit policy (manager 7) 0 a keyBody = q) :
    budget policy (manager 7) 0 a xs = q := by
  simp only [budget,only,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,price]

theorem one :
    budget policy (manager 7) 0 10 repeated = 2 * unit ∧
    budget policy (manager 7) 0 10 refused = 2 * unit ∧
    budget policy (manager 7) 0 11 repeated = 0 := by
  have addr : BodyCodec.decode accepted.val.body "contract_address" = some (manager 7).address :=
    (BrowserSubmission.submitted delivery).choose_spec.address
  have values := prices _ addr decoded
  have both : book repeated = [keyBody] := rfl
  have once : book refused = [keyBody] := rfl
  exact ⟨single both values.1,single once values.1,single both values.2⟩

theorem count :
    charges opening 0 10 repeated = [keyBody,keyBody] ∧
    charges opening 0 10 refused = [keyBody] ∧
    (ledger opening repeated).balance 10 0 = 2 * unit ∧
    (ledger opening refused).balance 10 0 = 4 * unit := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option exponentiation.threshold 512 in
set_option maxRecDepth 16384 in
theorem replayed :
    scan (step policy (manager 7)) (clean start) (posted opening repeated) = some (clean twice) ∧
    scan (step policy (manager 7)) (clean start) (posted opening refused) = some (clean staked) := by
  constructor
  case right =>
    rw [show posted opening refused = posted opening history from rfl]
    exact replay
  have list : posted opening repeated = [batch purchase,batch purchase] := rfl
  have route : FarmPosted.route (batch purchase).name = some .stake := rfl
  have input : FarmPosted.read approval.ticket .stake = some (.stake "alpha" (2 * unit)) := rfl
  simp only [list,scan,step,picked,route,input,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem timing :
    MultiSigner.Timed policy.users repeated ∧ MultiSigner.Timed policy.users refused := by
  have first := timed before purchase [] rfl
  constructor <;> intro l x r split <;>
    cases l with
    | nil => cases split
    | cons e l =>
      cases l with
      | nil => cases split; exact first
      | cons y l =>
        cases l with
        | nil => cases split; exact first
        | cons u l =>
          have len := congrArg List.length split
          simp [repeated,refused,history,before] at len

private theorem normal {xs : List (MultiSigner.Step PermitFunding.people 3)}
    (tagged : ∀ l x r, xs = l ++ .invoke x :: r →
      x.tag = some (0,accepted) ∧ MultiSigner.events l = MultiSigner.events before) :
    ¬ Other policy opening 0 10 xs := by
  rintro ⟨l,x,r,k,req,split,_,tag,_,alternative⟩
  obtain ⟨same,events⟩ := tagged l x r split
  rw [same] at tag
  cases tag
  apply onlyBrowser
  unfold SignedBudget.Alternative at alternative ⊢
  rw [MultiSigner.observations,events] at alternative
  rwa [MultiSigner.observations]

theorem ordinary :
    ¬ Other policy opening 0 10 repeated ∧ ¬ Other policy opening 0 10 refused := by
  constructor <;> apply normal <;> intro l x r split <;>
    cases l with
    | nil => cases split
    | cons e l =>
      cases l with
      | nil => cases split; exact ⟨rfl,rfl⟩
      | cons y l =>
        cases l with
        | nil => cases split; exact ⟨rfl,rfl⟩
        | cons u l =>
          have len := congrArg List.length split
          simp [repeated,refused,history,before] at len

private theorem repeat_case {xs : List (MultiSigner.Step PermitFunding.people 3)}
    (seen : scan (step policy (manager 7)) (clean start) (posted opening xs) = some (clean twice))
    (routed : MultiSigner.Timed policy.users xs)
    (normalRoute : ¬ Other policy opening 0 10 xs)
    (cash : (ledger opening xs).balance 10 0 = 2 * unit)
    (allowance : budget policy (manager 7) 0 10 xs = 2 * unit) :
    ∃ l b m r, charges opening 0 10 xs = l ++ b :: m ++ b :: r := by
  have over : (ledger opening xs).balance 10 0 + budget policy (manager 7) 0 10 xs <
      opening.balance 10 0 := by
    rw [cash,allowance]
    change 2 * unit + 2 * unit < 6 * unit
    decide
  exact (excess (wallet := 0) (coin := 10) (FarmPosted.initial (manager 7) 3)
    seen routed (fun _ => rfl) (by decide) over).resolve_left normalRoute

private theorem denied_case {xs : List (MultiSigner.Step PermitFunding.people 3)}
    (seen : scan (step policy (manager 7)) (clean start) (posted opening xs) = some (clean staked))
    (routed : MultiSigner.Timed policy.users xs)
    (normalRoute : ¬ Other policy opening 0 10 xs)
    (paidOnce : charges opening 0 10 xs = [keyBody]) :
    opening.balance 10 0 ≤ (ledger opening xs).balance 10 0 + budget policy (manager 7) 0 10 xs := by
  have once : (charges opening 0 10 xs).Nodup := by
    rw [paidOnce]
    exact List.nodup_cons.mpr ⟨by simp,.nil⟩
  exact within (wallet := 0) (coin := 10) (FarmPosted.initial (manager 7) 3)
    seen routed (fun _ => rfl) (by decide) normalRoute once

theorem replay_explained :
    (∃ l b m r, charges opening 0 10 repeated = l ++ b :: m ++ b :: r) ∧
    opening.balance 10 0 ≤ (ledger opening refused).balance 10 0 +
      budget policy (manager 7) 0 10 refused := by
  exact ⟨repeat_case replayed.1 timing.1 ordinary.1 count.2.2.1 one.1,
    denied_case replayed.2 timing.2 ordinary.2 count.2.1⟩

end SoraSwap.FarmAllowanceExamples

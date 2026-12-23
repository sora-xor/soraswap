/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueCases
import SoraSwap.QueueFunding

/-! Synthetic overlap of an account payer and a sponsor custody slot.
The fixture permits both to debit slot zero. It makes no claim that a
native signer can act for a custody account. The vault's fourteen units
include the nine reserved for payment and a five-unit floor. -/
namespace SoraSwap.QueueOverlapCases

open FeeCases (layout)
open SponsorCases (opening host user bill budget)
open SponsorPool (held liabilities)
open QueueRows (total)
open QueueLifecycle (run)
open QueueCases (unordered)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512

def funds (cash : Nat) : SponsorPayment.Store 2 :=
  {opening with ledger := {opening.ledger with
    supply := fun _ => cash
    balance := fun _ i => if i = 0 then cash else 0}}

def personal : FeeLimits.Bill := ⟨[1],5,[1],1⟩
def direct (cash : Nat) :=
  QueueAuthority.account layout (funds cash).ledger (fun _ _ => 0) personal
def program := QueueSponsor.direct host.terms user opening.book bill
def pending (cash : Nat) :=
  run QueueStore.empty [.enqueue 7 (direct cash) true,.enqueue 3 program true]

def accountHold (cash : Nat) :=
  total (pending cash).1.live (QueueAuthority.key [1] layout.gasPayer)
def vaultHold (cash : Nat) := total (pending cash).1.live (.vault [2] [1])
def claim (cash : Nat) := liabilities [[2]] (funds cash).book [1]
def liquid (cash : Nat) := held layout (funds cash) [1]

theorem valid (cash : Nat) : QueueStore.Valid (pending cash).1 := by
  exact (QueueLifecycle.history QueueStore.initial _).1

theorem backed (cash : Nat) (enough : 14 ≤ cash) :
    Ledger.Backed (funds cash).ledger ∧
    SponsorPool.Backed layout [[2]] (fun _ => 0) (funds cash) := by
  constructor
  · intro a
    change cash + (0 + 0) = cash
    simp
  · intro a
    change (opening.book [2] a).vault + 0 + 0 ≤ cash
    simp [opening,SponsorCases.book,SponsorCases.cell]
    split <;> simp <;> omega

theorem separate :
    SponsorPayment.ready host = true ∧ host.layout.gasPayer = layout.gasPayer ∧
    layout.gasPayer = layout.nexusPayer ∧
    FeeFunding.check layout (funds 14).ledger (fun _ _ => 0) (FeeDraft.components personal) = true ∧
    SponsorAdmission.accepts SponsorCases.policy host.terms user (funds 14).book bill = true ∧
    (pending 14).2 = [.queued,.queued] ∧
    (direct 14).limit (.authority [1] 0) = 14 ∧ program.limit (.vault [2] [1]) = 9 := by
  decide +kernel

theorem shortfall :
    accountHold 14 = 6 ∧ vaultHold 14 = 9 ∧
    accountHold 14 ≤ liquid 14 ∧ vaultHold 14 + budget.reserve = claim 14 ∧
    claim 14 ≤ liquid 14 ∧
    liquid 14 < accountHold 14 + vaultHold 14 ∧
    liquid 14 < accountHold 14 + claim 14 := by
  simp only [accountHold,vaultHold,unordered]
  decide +kernel

theorem covered :
    (pending 20).2 = [.queued,.queued] ∧ accountHold 20 = 6 ∧ vaultHold 20 = 9 ∧
    vaultHold 20 + budget.reserve = claim 20 ∧ accountHold 20 + claim 20 = liquid 20 := by
  simp only [accountHold,vaultHold,unordered]
  decide +kernel

def payAccount (s : SponsorPayment.Store 2) : Option (SponsorPayment.Store 2) := do
  let ledger ← Ledger.run FeeCases.accept s.ledger (FeeLedger.ops layout none personal)
  return {s with ledger}

def payProgram (s : SponsorPayment.Store 2) := SponsorPayment.post host user s bill

def remaining (s : SponsorPayment.Store 2) := (held layout s [1],(s.book [2] [1]).vault)

/- Covering both pending debits alone can still leave the vault underfunded. -/
theorem missing_floor :
    (pending 19).2 = [.queued,.queued] ∧
    accountHold 19 + vaultHold 19 ≤ liquid 19 ∧ liquid 19 < accountHold 19 + claim 19 ∧
    ((payAccount (funds 19)).bind payProgram).map remaining = some (4,5) := by
  simp only [accountHold,vaultHold,unordered]
  decide +kernel

theorem payment_order :
    (payAccount (funds 14)).isSome = true ∧ (payProgram (funds 14)).isSome = true ∧
    ((payAccount (funds 14)).bind payProgram).isNone = true ∧
    ((payProgram (funds 14)).bind payAccount).isNone = true ∧
    ((payAccount (funds 20)).bind payProgram).map remaining = some (5,5) ∧
    ((payProgram (funds 20)).bind payAccount).map remaining = some (5,5) := by
  decide +kernel

/- The two publication rows use the original admission snapshots. Their
payments consume a single advancing ledger, with the direct row first. -/
def accountRow (cash : Nat) : QueuePayers.Row 2 :=
  ⟨7,[0],FeeDraft.recommend FeeCases.start personal,layout,(funds cash).ledger,
    fun _ _ => 0,personal,personal,FeeCases.accept⟩

def programRow : SponsorHistory.Row 2 :=
  ⟨host,user,SponsorCases.policy,opening.book,bill,bill⟩

def entries (cash : Nat) : List (QueueMixed.Entry 2) :=
  [.direct (accountRow cash),.program 3 programRow]

theorem paid (cash : Nat) (choice : cash = 19 ∨ cash = 20) :
    ((payAccount (funds cash)).bind payProgram).isSome = true := by
  rcases choice with rfl | rfl <;> decide +kernel

def closed (cash : Nat) (choice : cash = 19 ∨ cash = 20) :=
  ((payAccount (funds cash)).bind payProgram).get (paid cash choice)

theorem mixed (cash : Nat) (choice : cash = 19 ∨ cash = 20) :
    QueueMixed.Batch layout [[2]] (pending cash).1 (funds cash)
      (entries cash) (closed cash choice) := by
  have done : (payAccount (funds cash)).bind payProgram = some (closed cash choice) :=
    (Option.some_get (paid cash choice)).symm
  cases step : Ledger.run FeeCases.accept (funds cash).ledger (FeeLedger.ops layout none personal) with
  | none => simp [payAccount,step] at done
  | some mid =>
    have directPaid : QueuePayers.Paid layout (pending cash).1 (funds cash).ledger
        (accountRow cash) mid := by
      have ceiling : FeeLimits.allowed (FeeDraft.components personal) personal = true := by
        decide +kernel
      refine ⟨rfl,rfl,rfl,FeeDraft.ordered personal,⟨fun _ => rfl,rfl,rfl⟩,
        ceiling,?_,?_,ceiling,step⟩
      · rcases choice with rfl | rfl <;> decide +kernel
      · rcases choice with rfl | rfl <;> decide +kernel
    have linked : QueueSettlement.Linked (QueueStore.release (pending cash).1 7) 3 programRow := by
      unfold QueueSettlement.Linked
      rcases choice with rfl | rfl <;> decide +kernel
    have verified : SponsorHistory.Verified layout [[2]] ⟨(funds cash).book,mid⟩
        programRow (closed cash choice) := by
      refine ⟨rfl,List.mem_cons_self,FeeDraft.ordered bill,?_,?_,SponsorPayment.exact.mp ?_⟩
      · decide +kernel
      · decide +kernel
      · simpa [payAccount,step,payProgram,programRow] using done
    exact .cons (.direct directPaid) (.cons (.program linked verified) (.nil _ _))

theorem mixed20 :
    QueueMixed.Batch layout [[2]] (pending 20).1 (funds 20)
      (entries 20) (closed 20 (.inr rfl)) := by
  exact mixed 20 (.inr rfl)

theorem mixed19 :
    QueueMixed.Batch layout [[2]] (pending 19).1 (funds 19)
      (entries 19) (closed 19 (.inl rfl)) := by
  exact mixed 19 (.inl rfl)

theorem initial :
    QueueBacking.Covers layout [[2]] (pending 20).1 (funds 20) (fun _ _ => 0) := by
  intro a i
  have rows : (pending 20).1.live = [(3,program.charges),(7,(direct 20).charges)] := by
    decide +kernel
  have absent : QueueRows.cost program.charges (QueueAuthority.key a i) = 0 := by
    apply QueueRows.absent
    intro mem
    obtain ⟨_,_,_,_,eq | ⟨_,_,eq⟩⟩ := QueueSponsor.only mem <;> cases eq
  unfold QueueBacking.required
  rw [rows,(QueueRows.movement (.refl _) _).1,(QueueRows.movement (.refl _) _).1,absent]
  unfold direct
  rw [QueueAuthority.amount,QueueSigner.amount]
  have vacant : total [] (QueueAuthority.key a i) = 0 := by rw [unordered]; rfl
  rw [vacant]
  by_cases slot : i = 0 <;> by_cases asset : a = [1] <;>
    simp [QueueBacking.programs,liabilities,funds,opening,SponsorCases.book,SponsorCases.cell,
      FeeLedger.paid,FeeLedger.storage,FeeLimits.part,personal,layout,slot,asset,
      eq_comm (a := ([1] : SigningFiles.Bytes))]

theorem preserved :
    QueueBacking.Covers layout [[2]] (QueueMixed.publish (pending 20).1 (entries 20))
      (closed 20 (.inr rfl)) (fun _ _ => 0) := by
  exact QueueBacking.preserved mixed20 (valid 20) (by decide +kernel) initial

theorem lost :
    Ledger.Backed (closed 19 (.inl rfl)).ledger ∧
    ¬ SponsorPool.Backed layout [[2]] (fun _ => 0) (closed 19 (.inl rfl)) := by
  refine ⟨QueueMixed.backed mixed19 (backed 19 (by decide +kernel)).1,fun h => ?_⟩
  have impossible : ¬ (liabilities [[2]] (closed 19 (.inl rfl)).book [1] + 0 ≤
      held layout (closed 19 (.inl rfl)) [1]) := by
    decide +kernel
  exact impossible (h [1])

def acceptsDirect (s : QueueStore.Store) (cash : Nat) :=
  QueueFunding.approve s 7 (direct cash)
    (QueueFunding.free layout [[2]] s (funds cash) (fun _ _ => 0))

def sponsorFirst := (run QueueStore.empty [.enqueue 3 program true]).1

theorem screen :
    acceptsDirect QueueStore.empty 14 = false ∧
    acceptsDirect QueueStore.empty 19 = false ∧
    acceptsDirect QueueStore.empty 20 = true ∧
    acceptsDirect sponsorFirst 19 = false ∧
    acceptsDirect sponsorFirst 20 = true := by
  decide +kernel

end SoraSwap.QueueOverlapCases

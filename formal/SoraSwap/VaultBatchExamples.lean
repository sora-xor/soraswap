/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.VaultBatch
import SoraSwap.VaultPostedExamples

/-!
Two vaults share an underlying asset but have separate custody and
share definitions. The signed-request fixtures supply synthetic tags
and permissions. These tests start at permit selection.
-/
namespace SoraSwap.VaultBatchExamples
open AssetInstruction (Resolution issue)
open AssetPermitExamples (approve resolve)
open VaultPostedExamples (cfg unit allow deposit redeem claim fund burn pay)
open CodeVaultDirectory (Directory project commit)
open VaultBatch (Registry Ready Notice one Paid)
open PostedHistory (Policy Batch batch lookup lookup_iff)

set_option exponentiation.threshold 512

def registry : Registry 3 1 2 :=
  ⟨"vaults.manager",fun k => if k = 0 then cfg else ⟨10,20,by decide,2,0,false,0⟩,
    fun k => if k = 0 then "pool" else "reserve",by decide +kernel,
    fun _ => "r",fun _ _ _ => Subsingleton.elim _ _⟩

def opening : Ledger.State 3 :=
  {VaultPostedExamples.opening with
    policy := fun a => if a = 20 then .unlimited else VaultPostedExamples.opening.policy a}

def start : Directory 3 1 2 := CodeVaultDirectory.initial registry.cfg opening 0
def funded := commit registry.cfg allow {start with slot := 5} 0 0 (.deposit (2 * unit))
def pending := commit registry.cfg allow {funded with slot := 6} 0 0 (.request 0 unit)
def paid := commit registry.cfg allow {pending with slot := 7} 0 0 (.claim 0)

def withResolver (ρ : Resolution 3) : Policy 3 := {VaultPostedExamples.policy with resolve := ρ}
def policy := withResolver {resolve with storage := {resolve.storage with scale := fun _ => 0}}

def first : Notice 3 1 2 := ⟨deposit.ticket,5,0,0,.deposit,.deposit (2 * unit),.deposit 0 (2 * unit)⟩
def second : Notice 3 1 2 := ⟨redeem.ticket,6,0,0,.request,.request 0 unit,.request 0 0 unit⟩
def third : Notice 3 1 2 := ⟨claim.ticket,7,0,0,.claim,.claim 0,.claim 0 0 unit⟩

def batches := [batch fund,batch burn,batch pay]
def heights := [5,6,7]
def notices := [first,second,third]

theorem initial : Ready registry start := by
  refine ⟨CodeVaultDirectory.initial_valid _ _ _,?_⟩
  intro k
  rw [start,CodeVaultDirectory.initial_project]
  refine VaultRelease.Valid.initial (l := opening) VaultPostedExamples.initial.sound.ledger ?_ _
  change opening.supply (registry.cfg k).share = 0
  unfold registry
  dsimp only
  split <;> rfl

variable {ρ : Resolution 3}

private theorem adapt {b : Batch 3} {a : AssetPermit.Approval 3}
    (ok : lookup VaultPostedExamples.policy b = some a)
    (same : ∀ vs, a.lines.mapM (issue ρ "alice" vs) = a.lines.mapM (issue resolve "alice" vs)) :
    lookup (withResolver ρ) b = some a := by
  obtain ⟨k,req,tag,name,issued⟩ := lookup_iff.mp ok
  obtain ⟨vs,decoded,ops⟩ := issued.issued
  refine lookup_iff.mpr ⟨k,req,tag,name,issued.sole,issued.valid,vs,decoded,?_⟩
  change a.lines.mapM (issue ρ "alice" vs) = some b.ops
  rw [same]
  exact ops

theorem selected (alice : ρ.account "alice" = some 0) :
    lookup (withResolver ρ) (batch fund) = some deposit ∧
    lookup (withResolver ρ) (batch burn) = some redeem ∧
    lookup (withResolver ρ) (batch pay) = some claim := by
  obtain ⟨x,y,z⟩ := VaultPostedExamples.selected
  refine ⟨adapt x ?_,adapt y ?_,adapt z ?_⟩
  all_goals
    intro vs
    simp only [deposit,redeem,claim,approve,List.mapM_cons,issue,AssetInstruction.Account.get,
      AssetInstruction.Asset.get,alice]
    rfl

theorem stepsWith (alice : ρ.account "alice" = some 0) :
    one registry start (withResolver ρ) (batch fund) 5 = some (funded,first) ∧
    one registry funded (withResolver ρ) (batch burn) 6 = some (pending,second) ∧
    one registry pending (withResolver ρ) (batch pay) 7 = some (paid,third) := by
  have who (k : Nat) : (withResolver ρ).resolve.account ((withResolver ρ).users k).account =
      some 0 := alice
  obtain ⟨x,y,z⟩ := selected alice
  simp only [one,x,y,z,Option.bind_eq_bind,Option.bind_some,who]
  exact ⟨rfl,rfl,rfl⟩

theorem steps :
    one registry start policy (batch fund) 5 = some (funded,first) ∧
    one registry funded policy (batch burn) 6 = some (pending,second) ∧
    one registry pending policy (batch pay) 7 = some (paid,third) := by
  exact stepsWith (ρ := policy.resolve) rfl

theorem certified (alice : ρ.account "alice" = some 0) :
    Paid registry start funded (withResolver ρ) fund first ∧
    Paid registry funded pending (withResolver ρ) burn second ∧
    Paid registry pending paid (withResolver ρ) pay third := by
  obtain ⟨x,y,z⟩ := stepsWith alice
  have a := (VaultBatch.accepted (x := fund) (l := funded.ledger) initial rfl x).1
  have b := (VaultBatch.accepted (x := burn) (l := pending.ledger) a.after rfl y).1
  have c := (VaultBatch.accepted (x := pay) (l := paid.ledger) b.after rfl z).1
  exact ⟨a,b,c⟩

theorem ready : Ready registry funded ∧ Ready registry pending ∧ Ready registry paid := by
  obtain ⟨a,b,c⟩ := certified (ρ := policy.resolve) rfl
  exact ⟨a.after,b.after,c.after⟩

theorem replay (p : SignerTimeline.Population) :
    PostedHistory.posted start.ledger (VaultPostedExamples.history p) = batches ∧
    MultiSigner.ledger start.ledger (VaultPostedExamples.history p) = paid.ledger ∧
    notices.map Notice.height = heights := by
  exact ⟨rfl,rfl,rfl⟩

theorem balances :
    (funded.totals 0).shares = 2 * unit ∧ funded.ledger.balance 10 1 = 2 * unit ∧
    pending.ledger.supply 30 = unit ∧ (pending.totals 0).pending = unit ∧
    pending.rows 0 = some (0,⟨0,unit,7⟩) ∧ (project pending 1).request 0 = none ∧
    paid.rows 0 = pending.rows 0 ∧ paid.status 0 = .paid ∧
    paid.index.next = 2 ∧ paid.index.byIndex 1 = some 0 ∧ paid.index.byIndex 2 = none ∧
    (paid.totals 0).pending = 0 ∧ (paid.totals 0).assets = unit ∧
    paid.ledger.balance 10 0 = unit ∧ paid.ledger.balance 10 1 = unit ∧
    paid.ledger.supply 10 = 2 * unit ∧ paid.ledger.balance 30 0 = unit ∧
    paid.totals 1 = start.totals 1 ∧ paid.ledger.balance 10 2 = start.ledger.balance 10 2 ∧
    paid.ledger.supply 20 = start.ledger.supply 20 := by
  repeat' first | apply And.intro | rfl

/-- A second payout fits the ledger, but the request is closed.
Both the burn and the payout are rejected if repeated. -/
theorem refused :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    one registry funded policy (batch pay) 7 = none ∧
    one registry funded policy (batch burn) 4 = none ∧
    one registry pending policy (batch burn) 6 = none ∧
    one registry pending policy (batch pay) 6 = none ∧
    one registry paid policy (batch burn) 8 = none ∧
    one registry paid policy (batch pay) 8 = none := by
  have choose := selected (ρ := policy.resolve) rfl
  change lookup policy _ = _ ∧ lookup policy _ = _ ∧ lookup policy _ = _ at choose
  simp only [one,choose.2.1,choose.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A second vault cannot reuse the request name or claim its payment,
even after an arbitrary continuation in the directory model. -/
theorem finality {u : Directory 3 1 2} (later : CodeVaultDirectory.Later registry.cfg paid u)
    (grant : Ledger.Admit 3) (actor : Fin 3) (q : Nat) :
    CodeVaultDirectory.execute registry.cfg grant u 1 actor (.claim 0) = none ∧
    CodeVaultDirectory.execute registry.cfg grant u 1 actor (.request 0 q) = none := by
  exact (certified (ρ := policy.resolve) rfl).2.2.final rfl later grant 1 actor q

def shared : Registry 3 1 2 :=
  {registry with cfg := fun k => {registry.cfg k with custody := 1}}

/-- A successful standalone ledger transfer is insufficient when both
vaults use the same custody account for the same underlying asset. -/
theorem conflict :
    one shared start policy (batch fund) 5 = some (funded,first) ∧
    one shared funded policy (batch burn) 6 = some (pending,second) ∧
    (Ledger.run allow pending.ledger pay.inv.ops).isSome = true ∧
    VaultBatch.isolated shared 0 0 (.claim 0) = false ∧
    one shared pending policy (batch pay) 7 = none := by
  have choose := selected (ρ := policy.resolve) rfl
  change lookup policy _ = _ ∧ lookup policy _ = _ ∧ lookup policy _ = _ at choose
  simp only [one,choose.1,choose.2.1,choose.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.VaultBatchExamples

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultReceipt
import SoraSwap.Privacy

/-!
Two-run information flow for the receipt. Retain the public call,
configuration (except owner), the requested row on claim, or just its
occupancy and the available shares on burn. No initial balances,
directory order, other customers' records or signer material are needed.
Admission is an additional observable, independent only if decisions match.
-/
namespace SoraSwap.CodeVaultPrivacy
open CodeVaultReceipt (Receipt resolve values report observe)
open CodeVaultIndex (Book)
open CodeVaultSelect (select Accurate Encoding)
open CodeVaultSpec (spec)
open CodePolicy (Loaded)
open Vault (Config State)
open VaultExecution (Call)

variable {n m : Nat}

def strip (c : Config n) := {c with owner := c.custody}

def reset (n m : Nat) : State n m :=
  ⟨⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩,0,0,0,0,0,fun _ => none,fun _ => .waiting⟩

def mask (b : Book n m) (a : Fin n) : Call m → Book n m
  | .deposit _ => ⟨reset n m,CodeVaultIndex.empty⟩
  | .request id _ =>
    ⟨{reset n m with
      shares := b.state.shares
      request := fun _ => (b.state.request id).map (fun _ => ⟨a,0,0⟩)},CodeVaultIndex.empty⟩
  | .claim id =>
    ⟨{reset n m with
      slot := b.state.slot
      request := fun _ => b.state.request id
      status := fun _ => b.state.status id},CodeVaultIndex.empty⟩

def projected (z : Encoding) (c : Config n) (b : Book n m) (a : Fin n)
    (op : Call m) : Option (Receipt n) := do
  let r := spec (select z c b.state a op)
  let items ← (values r).mapM (resolve c b a op)
  return ⟨r,items,VaultJournal.queue c b.state a op⟩

theorem reads (z : Encoding) (c : Config n) (b : Book n m) (a : Fin n) (op : Call m) :
    select z (strip c) (mask b a op).state a op = select z c b.state a op ∧
    resolve (strip c) (mask b a op) a op = resolve c b a op ∧
    VaultJournal.queue (strip c) (mask b a op).state a op = VaultJournal.queue c b.state a op := by
  cases op with
  | deposit q => exact ⟨rfl,rfl,rfl⟩
  | claim id => exact ⟨rfl,rfl,rfl⟩
  | request id q =>
    refine ⟨?_,rfl,?_⟩ <;>
      simp [select,CodeVaultSelect.request,VaultJournal.queue,mask,strip,Vault.quantum] <;> rfl

variable {x : Loaded} {c : Config n} {z : Encoding} {b : Book n m} {a : Fin n} {op : Call m}

theorem disclosure (ok : CodeVaultImage.Checked x) (layout : Accurate z c b.state) :
    report x.file z c b a op = projected z (strip c) (mask b a op) a op := by
  obtain ⟨chosen,pub,proposed⟩ := reads z c b a op
  rw [projected,chosen,pub,proposed]
  obtain ⟨_,read,result⟩ := CodeVaultReceipt.captured (a := a) (op := op) ok layout
  simp [read,result]

theorem independent (ok : CodeVaultImage.Checked x) (a : Fin n) (op : Call m) (z : Encoding)
    (cs : Privacy.Secrets → Config n) (bs : Privacy.Secrets → Book n m)
    (layout : ∀ i, Accurate z (cs i) (bs i).state)
    (same : ∀ i j, strip (cs i) = strip (cs j) ∧ mask (bs i) a op = mask (bs j) a op) :
    ∀ i j, report x.file z (cs i) (bs i) a op = report x.file z (cs j) (bs j) a op := by
  intro i j
  rw [disclosure ok (layout i),disclosure ok (layout j),(same i j).1,(same i j).2]

theorem admission {c' : Config n} {b' : Book n m} {grant other : Ledger.Admit n}
    (ok : CodeVaultImage.Checked x) (one : Accurate z c b.state) (two : Accurate z c' b'.state)
    (config : strip c = strip c') (same : mask b a op = mask b' a op) :
    observe x.file z c grant b a op = observe x.file z c' other b' a op ↔
      (CodeVaultCommit.execute x.file z c grant b a op).isSome =
        (CodeVaultCommit.execute x.file z c' other b' a op).isSome := by
  simp only [observe,disclosure ok one,disclosure ok two,config,same,Prod.mk.injEq,true_and]

end SoraSwap.CodeVaultPrivacy

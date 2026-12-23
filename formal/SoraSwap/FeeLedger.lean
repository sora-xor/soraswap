/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeLimits
import SoraSwap.Accounting

/-! Ordered principal movements for an authority-paid fee suffix.
Each balance index includes scope. Charge recipients may coincide
with each other or the payer. Storage, when present, is a separate
body transfer. The host still attempts zero storage transfers. Erase
zero principal here, leaving row creation and removal to native semantics. -/
namespace SoraSwap.FeeLedger

open Ledger (Asset State Op Admit run Backed debit credit issued destroyed)
open SigningFiles (Bytes)
open FeeLimits (Bill part charges)
open Accounting (sumFor)
open ManifestFees (Canonical total)

structure Layout (n : Nat) where
  index : Bytes → Asset
  faithful : ∀ x y, index x = index y ↔ x = y
  owner : Fin n → Bytes
  pinPayer : Fin n
  treasury : Fin n
  gasPayer : Fin n
  receiver : Fin n
  nexusPayer : Fin n

structure Storage where
  asset : Bytes
  amount : Nat

variable {n : Nat}

def Owned (l : Layout n) (who : Bytes) (pin : Option Storage) :=
  (pin.isSome → l.owner l.pinPayer = who) ∧
  l.owner l.gasPayer = who ∧ l.owner l.nexusPayer = who

def storage (p : Option Storage) (a : Bytes) :=
  match p with
  | none => 0
  | some s => part s.asset a s.amount

def ops (l : Layout n) (p : Option Storage) (b : Bill) : List (Op n) :=
  (match p with
  | none => []
  | some s => if s.amount = 0 then [] else [⟨l.index s.asset,.transfer l.pinPayer l.treasury s.amount⟩]) ++
  (if b.gasAmount = 0 then [] else
    [⟨l.index b.gasAsset,.transfer l.gasPayer l.receiver b.gasAmount⟩]) ++
  (if b.nexusAmount = 0 then [] else
    [⟨l.index b.nexusAsset,.burn l.nexusPayer b.nexusAmount⟩])

def paid (l : Layout n) (p : Option Storage) (b : Bill) (a : Bytes) (i : Fin n) :=
  (if i = l.pinPayer then storage p a else 0) +
  (if i = l.gasPayer then part b.gasAsset a b.gasAmount else 0) +
  (if i = l.nexusPayer then part b.nexusAsset a b.nexusAmount else 0)

def received (l : Layout n) (p : Option Storage) (b : Bill) (a : Bytes) (i : Fin n) :=
  (if i = l.treasury then storage p a else 0) +
  (if i = l.receiver then part b.gasAsset a b.gasAmount else 0)

variable {l : Layout n} {p : Option Storage} {b : Bill} {s t : State n} {auth : Admit n}
  {who : Bytes} {i : Fin n} {ls : List ManifestFees.Charge}

theorem swap (v : Nat) (x y : Prop) [Decidable x] [Decidable y] :
    (if x then if y then v else 0 else 0) = (if y then if x then v else 0 else 0) := by
  split <;> split <;> simp_all

theorem totals (l : Layout n) (p : Option Storage) (b : Bill) (a : Bytes) (i : Fin n) :
    sumFor (l.index a) (debit i) (ops l p b) = paid l p b a i ∧
    sumFor (l.index a) (credit i) (ops l p b) = received l p b a i ∧
    sumFor (l.index a) destroyed (ops l p b) = part b.nexusAsset a b.nexusAmount ∧
    sumFor (l.index a) issued (ops l p b) = 0 := by
  have pin : p = none ∨ (∃ s, p = some s ∧ s.amount = 0) ∨
      ∃ s, p = some s ∧ s.amount ≠ 0 := by cases p <;> simp <;> grind
  rcases pin with rfl | ⟨s,rfl,h⟩ | ⟨s,rfl,h⟩ <;>
    by_cases gas : b.gasAmount = 0 <;> by_cases root : b.nexusAmount = 0 <;>
    simp_all [ops,sumFor,debit,credit,destroyed,issued,paid,received,storage,part,l.faithful,
      Nat.add_assoc,swap]

theorem accounting (ok : run auth s (ops l p b) = some t) (a : Bytes) (i : Fin n) :
    t.balance (l.index a) i + paid l p b a i = s.balance (l.index a) i + received l p b a i ∧
    t.supply (l.index a) + part b.nexusAsset a b.nexusAmount = s.supply (l.index a) := by
  obtain ⟨outgoing,incoming,burn,mint⟩ := totals l p b a i
  simpa only [outgoing,incoming,burn,mint,Nat.add_zero] using Accounting.exact_batch (l.index a) i ok

theorem other_owner (ok : run auth s (ops l p b) = some t)
    (owned : Owned l who p) (other : l.owner i ≠ who) (a : Bytes) :
    t.balance (l.index a) i = s.balance (l.index a) i + received l p b a i := by
  obtain ⟨pin,g,r⟩ := owned
  have x : i ≠ l.gasPayer := by grind
  have y : i ≠ l.nexusPayer := by grind
  have z : paid l p b a i = 0 := by
    cases p <;> simp [paid,storage,x,y] at pin ⊢ <;> grind
  simpa only [z,Nat.add_zero] using (accounting ok a i).1

theorem spending (canonical : Canonical ls) (allowed : FeeLimits.allowed ls b = true)
    (l : Layout n) (p : Option Storage) (a : Bytes) (i : Fin n) :
    paid l p b a i ≤ storage p a + total a ls := by
  have bound := FeeLimits.bounded canonical allowed a
  rw [FeeLimits.gross] at bound
  unfold paid
  split <;> split <;> split <;> omega

theorem loss (ok : run auth s (ops l p b) = some t)
    (canonical : Canonical ls) (allowed : FeeLimits.allowed ls b = true) (a : Bytes) (i : Fin n) :
    s.balance (l.index a) i ≤ t.balance (l.index a) i + storage p a + total a ls := by
  have h := (accounting ok a i).1
  have le := spending canonical allowed l p a i
  omega

theorem backed (ok : run auth s (ops l p b) = some t) (h : Backed s) : Backed t := by
  simpa [Ledger.commit,ok] using Ledger.batch_preserves auth (ops l p b) h

end SoraSwap.FeeLedger

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorFlows
import SoraSwap.FeeOwner

/-! Execute each program debit and the physical movement it authorizes
in one disposable transaction. The book is a liability of the common
global custody account, not an additional liquid balance. -/
namespace SoraSwap.SponsorPayment

open SigningFiles (Bytes)
open ManifestFees (Charge Canonical total)
open SponsorPolicy (Request)
open SponsorCapacity (Book Terms)
open SponsorFlows (Decisions)
open FeeLedger (Layout Owned ops)
open Ledger (Admit State Op)
open FeeLimits (Bill charges)

variable {n : Nat}

structure Host (n : Nat) where
  layout : Layout n
  custody : Bytes
  authorize : Admit n
  decisions : Decisions
  terms : Terms

def ready (h : Host n) :=
  h.layout.gasPayer == h.layout.nexusPayer && h.layout.owner h.layout.gasPayer == h.custody

structure Store (n : Nat) where
  book : Book
  ledger : State n

def move (l : Layout n) (x : Charge) : Op n :=
  ⟨l.index x.asset,match x.kind with
    | .pipelineGas => .transfer l.gasPayer l.receiver x.amount
    | .nexus => .burn l.nexusPayer x.amount⟩

def step (h : Host n) (q : Request) (s : Store n) (x : Charge) : Option (Store n) := do
  let book ← SponsorFlows.one h.decisions h.terms q s.book x
  let ledger ← Ledger.step h.authorize s.ledger (move h.layout x)
  return ⟨book,ledger⟩

def applyAll (h : Host n) (q : Request) (s : Store n) : List Charge → Option (Store n)
  | [] => some s
  | x :: xs => (step h q s x).bind fun u => applyAll h q u xs

def post (h : Host n) (q : Request) (s : Store n) (b : Bill) :=
  if ready h && q.intent.sponsor == some (q.program,q.revision) then
    applyAll h q s (charges b)
  else none

variable {h : Host n} {q : Request} {s u : Store n} {b : Bill} {xs : List Charge}

theorem operations (l : Layout n) (b : Bill) :
    (charges b).map (move l) = ops l none b := by
  unfold charges FeeLimits.row ops
  split <;> split <;> rfl

theorem paired : applyAll h q s xs = some u ↔
    SponsorFlows.run h.decisions h.terms q s.book xs = some u.book ∧
    Ledger.run h.authorize s.ledger (xs.map (move h.layout)) = some u.ledger := by
  induction xs generalizing s with
  | nil => cases s; cases u; simp [applyAll,SponsorFlows.run,Ledger.run]
  | cons x xs ih =>
    rw [applyAll,SponsorFlows.run,List.map_cons,Ledger.run]
    cases h₁ : SponsorFlows.one h.decisions h.terms q s.book x <;>
      cases h₂ : Ledger.step h.authorize s.ledger (move h.layout x) <;>
      simp [step,h₁,h₂,ih]

structure Paid (h : Host n) (q : Request) (s : Store n) (b : Bill) (u : Store n) : Prop where
  slot : h.layout.gasPayer = h.layout.nexusPayer
  owner : h.layout.owner h.layout.gasPayer = h.custody
  selected : q.intent.sponsor = some (q.program,q.revision)
  debits : SponsorFlows.run h.decisions h.terms q s.book (charges b) = some u.book
  movement : Ledger.run h.authorize s.ledger (ops h.layout none b) = some u.ledger

theorem exact : post h q s b = some u ↔ Paid h q s b u := by
  simp [post,ready,paired,operations,and_assoc]
  constructor
  · rintro ⟨a,c,d,e,f⟩; exact ⟨a,c,d,e,f⟩
  · rintro ⟨a,c,d,e,f⟩; exact ⟨a,c,d,e,f⟩

theorem owned (ok : Paid h q s b u) : Owned h.layout h.custody none := by
  exact ⟨by simp,ok.owner,by rw [← ok.slot,ok.owner]⟩

theorem effects (ok : Paid h q s b u) (signed : Canonical q.intent.limits) :
    FeeOwner.Effects h.layout h.custody none b q.intent.limits s.ledger u.ledger := by
  exact FeeOwner.effects ok.movement (owned ok) signed (SponsorFlows.permission ok.debits).1

theorem user (ok : Paid h q s b u) {i : Fin n} (other : h.layout.owner i ≠ h.custody)
    (a : Bytes) :
    u.ledger.balance (h.layout.index a) i = s.ledger.balance (h.layout.index a) i +
      if i = h.layout.receiver then FeeLimits.part b.gasAsset a b.gasAmount else 0 := by
  simpa [FeeLedger.received,FeeLedger.storage] using
    FeeLedger.other_owner ok.movement (owned ok) other a

theorem drop_second {v : Store n} {x y : Charge} (first : step h q s x = some v)
    (second : step h q v y = none) :
    applyAll h q s [x,y] = none ∧ (applyAll h q s [x,y]).getD s = s := by
  simp [applyAll,first,second]

theorem drop_physical {x : Charge}
    (denied : Ledger.step h.authorize s.ledger (move h.layout x) = none) :
    step h q s x = none := by
  simp [step,denied]

end SoraSwap.SponsorPayment

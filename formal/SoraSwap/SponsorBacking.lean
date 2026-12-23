/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorVault

/-! A self-transfer changes no liquid balance. Distinguish a new
deposit from a claim funded out of an existing custody surplus. -/
namespace SoraSwap.SponsorBacking

open SigningFiles (Bytes)
open SponsorPayment (Store)
open SponsorVault (Posted current)
open SponsorMandate (Context Call op source target)
open SponsorPool (held liabilities Backed)

variable {n : Nat}

def quantity (c : Call) (a : Bytes) :=
  if a = c.key.asset then c.amount else 0

def deposit (c : Call) (a : Bytes) :=
  if c.action = .fund then quantity c a else 0

def payout (c : Call) (a : Bytes) :=
  if c.action = .withdraw then quantity c a else 0

def inside (h : Context n) (v : Nat) :=
  if h.peer = h.layout.gasPayer then v else 0

variable {h : Context n} {c : Call} {s u : Store n} {ps : List Bytes} {r : Bytes → Nat}

theorem physical (ok : Posted h c s u) (a : Bytes) (i : Fin n) :
    u.ledger.balance (h.layout.index a) i +
        (if i = source h c.action then quantity c a else 0) =
      s.ledger.balance (h.layout.index a) i +
        (if i = target h c.action then quantity c a else 0) ∧
    u.ledger.supply (h.layout.index a) = s.ledger.supply (h.layout.index a) ∧
    u.ledger.policy (h.layout.index a) = s.ledger.policy (h.layout.index a) := by
  by_cases eq : a = c.key.asset
  · subst a
    obtain ⟨_,atSlot,supply⟩ := Ledger.exact_step ok.movement
    refine ⟨?_,?_,Ledger.transfer_policy ok.movement⟩
    · simpa [op,quantity,Ledger.debit,Ledger.credit] using (atSlot i).2
    · simpa [op,Ledger.destroyed,Ledger.issued] using supply
  · obtain ⟨policy,supply,same⟩ := Ledger.frame ok.movement (h.layout.index a)
      (by simp [op,h.layout.faithful,eq])
    simp [quantity,eq,policy,supply,same]

theorem custody (ok : Posted h c s u) (a : Bytes) :
    held h.layout u a + payout c a + inside h (deposit c a) =
    held h.layout s a + deposit c a + inside h (payout c a) := by
  have eq := (physical ok a h.layout.gasPayer).1
  cases act : c.action <;>
    simp [source,target,act,deposit,payout,inside,held,eq_comm (a := h.peer)] at eq ⊢ <;> omega

theorem principal (ok : Posted h c s u) (p a : Bytes) :
    (u.book p a).vault + (if p = c.key.program then payout c a else 0) =
      (s.book p a).vault + (if p = c.key.program then deposit c a else 0) := by
  by_cases eq : p = c.key.program
  · subst p
    by_cases asset : a = c.key.asset
    · subst a
      cases act : c.action with
      | fund => simpa [deposit,payout,quantity,act,current] using (SponsorVault.funded ok act).1
      | withdraw =>
        simpa [deposit,payout,quantity,act,current] using (SponsorVault.withdrawn ok act).1
    · simp [SponsorVault.away ok (a := a) (.inr asset),payout,deposit,quantity,asset]
  · simp [eq,SponsorVault.away ok (p := p) (.inl eq)]

theorem unrelated (ok : Posted h c s u) (outside : c.key.program ∉ ps) (a : Bytes) :
    liabilities ps u.book a = liabilities ps s.book a := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  rw [SponsorVault.away ok (p := p) (a := a) (.inl (by grind))]

theorem claims (ok : Posted h c s u) (unique : ps.Nodup) (mem : c.key.program ∈ ps)
    (a : Bytes) :
    liabilities ps u.book a + payout c a = liabilities ps s.book a + deposit c a := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp unique
    simp only [liabilities,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with eq | inside
    · subst p
      have rest := unrelated ok apart a
      have top := principal ok c.key.program a
      simp only [liabilities,ite_true] at rest top
      omega
    · have same := SponsorVault.away ok (p := p) (a := a) (.inl (by grind))
      have rest := ih tail inside
      unfold liabilities at rest
      rw [same,Nat.add_assoc,rest,Nat.add_assoc]

theorem reconcile (ok : Posted h c s u) (unique : ps.Nodup) (mem : c.key.program ∈ ps)
    (a : Bytes) :
    held h.layout u a + liabilities ps s.book a + inside h (deposit c a) =
    held h.layout s a + liabilities ps u.book a + inside h (payout c a) := by
  have eq := custody ok a
  have claim := claims ok unique mem a
  omega

theorem criterion (ok : Posted h c s u) (unique : ps.Nodup) (mem : c.key.program ∈ ps)
    (start : Backed h.layout ps r s) :
    Backed h.layout ps r u ↔
      (c.action = .fund → h.peer = h.layout.gasPayer →
        liabilities ps s.book c.key.asset + r c.key.asset + c.amount ≤
          held h.layout s c.key.asset) := by
  constructor
  · intro last act self
    have eq := reconcile ok unique mem c.key.asset
    have bound := last c.key.asset
    simp [deposit,payout,quantity,inside,act,self] at eq
    omega
  · intro enough a
    have eq := reconcile ok unique mem a
    have opening := start a
    by_cases act : c.action = .fund
    · by_cases self : h.peer = h.layout.gasPayer
      · by_cases matchAsset : a = c.key.asset
        · subst a
          have bound := enough act self
          simp [deposit,quantity,inside,act,self] at eq
          omega
        · simp [deposit,quantity,matchAsset] at eq
          simp [inside] at eq
          omega
      · simp [inside,self] at eq; omega
    · simp [deposit,act,inside] at eq; omega

theorem external_deposit (ok : Posted h c s u) (act : c.action = .fund)
    (different : ∀ g, h.program c.key.program = some g → g.sponsor ≠ h.custody) :
    h.peer ≠ h.layout.gasPayer := by
  obtain ⟨g,get,_,_,slot,peer,_⟩ := SponsorMandate.approved.mp ok.permission
  intro same
  rw [same,slot,act,SponsorMandate.counterparty] at peer
  exact different g get peer.symm

end SoraSwap.SponsorBacking

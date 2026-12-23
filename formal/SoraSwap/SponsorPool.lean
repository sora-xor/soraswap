/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorPayment

/-! The same custody key can back several program vaults and unrelated
reserves. The reserve argument excludes the listed vaults. Keep the
credit when the gas receiver is the custody account itself. -/
namespace SoraSwap.SponsorPool

open SigningFiles (Bytes)
open SponsorPolicy (Request)
open SponsorCapacity (Book)
open SponsorPayment (Host Store Paid)
open FeeLimits (Bill charges part)
open ManifestFees (total)
open FeeLedger (Layout)

variable {n : Nat}

def liabilities (ps : List Bytes) (m : Book) (a : Bytes) :=
  (ps.map fun p => (m p a).vault).sum

def held (l : Layout n) (s : Store n) (a : Bytes) :=
  s.ledger.balance (l.index a) l.gasPayer

def extra (l : Layout n) (b : Bill) (a : Bytes) :=
  if l.gasPayer = l.receiver then part b.gasAsset a b.gasAmount else 0

def Backed (l : Layout n) (ps : List Bytes) (reserve : Bytes → Nat) (s : Store n) :=
  ∀ a, liabilities ps s.book a + reserve a ≤ held l s a

variable {h : Host n} {q : Request} {s u : Store n} {b : Bill} {ps : List Bytes}
  {r : Bytes → Nat}

theorem physical (ok : Paid h q s b u) (a : Bytes) :
    held h.layout u a + total a (charges b) = held h.layout s a + extra h.layout b a := by
  have h₁ := (FeeLedger.accounting ok.movement a h.layout.gasPayer).1
  simpa [held,extra,FeeLedger.paid,FeeLedger.received,FeeLedger.storage,
    ← ok.slot,FeeLimits.gross] using h₁

theorem unselected (ok : Paid h q s b u) (outside : q.program ∉ ps) (a : Bytes) :
    liabilities ps u.book a = liabilities ps s.book a := by
  unfold liabilities
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  rw [SponsorFlows.away ok.debits (p := p) (a := a) (.inl (by grind))]

theorem vaults (ok : Paid h q s b u) (unique : ps.Nodup) (selected : q.program ∈ ps)
    (a : Bytes) :
    liabilities ps u.book a + total a (charges b) = liabilities ps s.book a := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp unique
    simp only [liabilities,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp selected with eq | mem
    · subst p
      have rest := unselected ok away a
      have first := SponsorFlows.funds ok.debits a
      unfold liabilities at rest
      omega
    · have same := SponsorFlows.away ok.debits (p := p) (a := a) (.inl (by grind))
      have rest := ih tail mem
      unfold liabilities at rest
      rw [same,Nat.add_assoc,rest]

theorem reconcile (ok : Paid h q s b u) (unique : ps.Nodup) (selected : q.program ∈ ps)
    (a : Bytes) :
    held h.layout u a + liabilities ps s.book a =
      held h.layout s a + liabilities ps u.book a + extra h.layout b a := by
  have h₁ := physical ok a
  have h₂ := vaults ok unique selected a
  omega

theorem preserved (ok : Paid h q s b u) (unique : ps.Nodup) (selected : q.program ∈ ps)
    (start : Backed h.layout ps r s) : Backed h.layout ps r u := by
  intro a
  have eq := reconcile ok unique selected a
  have before := start a
  omega

theorem program (ok : Paid h q s b u) (a : Bytes) :
    held h.layout u a + (s.book q.program a).vault =
      held h.layout s a + (u.book q.program a).vault + extra h.layout b a := by
  have h₁ := physical ok a
  have h₂ := SponsorFlows.funds ok.debits a
  omega

theorem steady (ok : Paid h q s b u) (unique : ps.Nodup) (selected : q.program ∈ ps)
    (apart : h.layout.gasPayer ≠ h.layout.receiver) (a : Bytes) :
    held h.layout u a - liabilities ps u.book a = held h.layout s a - liabilities ps s.book a := by
  have eq := reconcile ok unique selected a
  simp [extra,apart] at eq
  omega

end SoraSwap.SponsorPool

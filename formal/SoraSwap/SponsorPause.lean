/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorVault
import SoraSwap.SponsorAdmission

/-! A program snapshot that permits withdrawal cannot also authorize
a direct fee charge. This is a same-snapshot result. A fee assessment
can see later lifecycle changes or a different program. -/
namespace SoraSwap.SponsorPause

open SigningFiles (Bytes)
open SponsorMandate (Context Call Life)
open SponsorPolicy (Request Policy Approved)
open SponsorPayment (Store Host Paid)
open FeeLimits (Bill charges)

def phase : Life → SponsorPolicy.Life
  | .staged | .paused => .inactive
  | .active => .active
  | .closing => .closing
  | .closed => .closed

variable {n : Nat}

def Consistent (h : Context n) (p : Bytes) (f : Policy) :=
  ∀ g b, h.program p = some g → f.programs p = some b →
    b.lifecycle = phase g.life ∧ b.scheduled.isSome = g.scheduled

variable {h : Context n} {c : Call} {f : Policy} {q : Request}
  {s u : Store n} {b : Bill} {host : Host n}

theorem disjoint (act : c.action = .withdraw) (accepted : SponsorMandate.accepts h c)
    (same : q.program = c.key.program) (snapshot : Consistent h q.program f) :
    ¬ Approved f q := by
  intro ok
  obtain ⟨g,get,_,life,schedule,_⟩ := SponsorMandate.payout act accepted
  obtain ⟨program,lookup,active⟩ := ok.available
  rw [← same] at get
  obtain ⟨stage,scheduled⟩ := snapshot g program get lookup
  have off : program.scheduled = none := by
    rw [schedule] at scheduled
    simpa using scheduled
  rcases life with e | e <;>
    simp [SponsorPolicy.active,SponsorPolicy.due,off,stage,phase,e] at active

theorem refused (act : c.action = .withdraw) (accepted : SponsorMandate.accepts h c)
    (same : q.program = c.key.program) (snapshot : Consistent h q.program f)
    (t : SponsorCapacity.Terms) (m : SponsorCapacity.Book) (quote : Bill) :
    SponsorAdmission.accepts f t q m quote = false := by
  have denied := disjoint act accepted same snapshot
  simp [SponsorAdmission.accepts,SponsorPolicy.exact,denied]

theorem noCharge (act : c.action = .withdraw) (accepted : SponsorMandate.accepts h c)
    (same : q.program = c.key.program)
    (snapshot : ∀ kind, Consistent h q.program (host.decisions kind)) (paid : Paid host q s b u) :
    charges b = [] ∧ u.book = s.book ∧ u.ledger = s.ledger := by
  have empty : charges b = [] := by
    cases xs : charges b with
    | nil => rfl
    | cons x rest =>
      exact (disjoint act accepted same (snapshot x.kind)
        ((SponsorFlows.permission paid.debits).2 x (by simp [xs]))).elim
  have book := paid.debits
  have movement := paid.movement
  rw [empty,SponsorFlows.run] at book
  rw [← SponsorPayment.operations,empty,List.map_nil,Ledger.run] at movement
  exact ⟨empty,(Option.some.inj book).symm,(Option.some.inj movement).symm⟩

theorem locked (ok : SponsorVault.Posted h c s u) (act : c.action = .withdraw)
    {x : SponsorLocks.Row} (mem : some x ∈ h.leases) (active : SponsorLocks.live c.key x) :
    ∃ e z, SponsorLocks.value (h.usage.executed x.id) = some e ∧
      SponsorLocks.value (h.usage.settled x.id) = some z ∧
      max e z ≤ x.allocation ∧
      c.amount + (x.allocation - max e z) ≤ SponsorVault.current s.book c := by
  have claim := ok.claim
  rw [SponsorVault.adjust,act] at claim
  obtain ⟨_,eq,_,r,scan,bound⟩ := SponsorVault.releases.mp claim
  obtain ⟨e,z,ex,se,split,le⟩ := SponsorLocks.allocation scan mem active
  exact ⟨e,z,ex,se,by omega,by omega⟩

end SoraSwap.SponsorPause

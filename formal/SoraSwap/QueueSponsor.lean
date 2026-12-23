/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueStore
import SoraSwap.SponsorHistory

/-! The direct validated quote exports no lease map. Each charged
global asset consumes the program vault and three budget windows.
A revision selects terms but does not distinguish competing holds. -/
namespace SoraSwap.QueueSponsor

open SigningFiles (Bytes)
open QueueRows (Resource keys cost make total)
open QueueStore (Quote Store Valid reserve release)
open SponsorPolicy (Request Policy)
open SponsorCapacity (Terms Book Budget Window windows remaining)
open SponsorAdmission (accepts)
open FeeLimits (Bill charges)
open FeeDraft (components)

def charge (b : Bill) (a : Bytes) := ManifestFees.total a (components b)

def limit (d : Budget) : Window → Nat
  | .block _ => d.block
  | .program _ => d.program
  | .user .. => d.user

def affected (t : Terms) (q : Request) (a : Bytes) :=
  match t.lookup q.program q.revision a with
  | none => []
  | some d => Resource.vault q.program a ::
      (SponsorCapacity.keys q d).map (Resource.window q.program a)

def resources (t : Terms) (q : Request) (b : Bill) :=
  (components b).flatMap fun x => affected t q x.asset

def amount (b : Bill) : Resource → Nat
  | .vault _ a | .window _ a _ => charge b a
  | _ => 0

def capacity (t : Terms) (q : Request) (m : Book) : Resource → Nat
  | .vault p a => ((t.lookup p q.revision a).map fun d =>
      remaining (m p a).vault d.reserve).getD 0
  | .window p a w => ((t.lookup p q.revision a).map fun d =>
      remaining (limit d w) ((m p a).spent w)).getD 0
  | _ => 0

def direct (t : Terms) (q : Request) (m : Book) (b : Bill) : Quote :=
  ⟨make (resources t q b) (amount b),capacity t q m⟩

variable {q : Request} {b : Bill} {a : Bytes} {t : Terms} {m : Book} {d : Budget} {f : Policy}
  {s u : Store} {i : Nat} {w : Window} {k : Resource} {cap : Nat}

theorem ceilings (mem : (w,cap) ∈ windows q d) : limit d w = cap := by
  simp [windows] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem usable (ok : accepts f t q m b) (pos : 0 < charge b a) :
    ∃ d, t.lookup q.program q.revision a = some d ∧
      SponsorCapacity.Capacity q d (m q.program a) (charge b a) := by
  obtain ⟨x,mem,rfl⟩ := SponsorAdmission.positive pos
  obtain ⟨_,_,d,found,room⟩ := (SponsorAdmission.exact.mp ok).2.2 x mem
  exact ⟨d,found,by rw [charge,SponsorAdmission.totals]; exact room⟩

theorem selected (m : Book) (pos : 0 < charge b a)
    (found : t.lookup q.program q.revision a = some d) :
    .vault q.program a ∈ keys (direct t q m b).charges ∧
    ∀ w ∈ SponsorCapacity.keys q d, .window q.program a w ∈ keys (direct t q m b).charges := by
  obtain ⟨x,mem,eq⟩ := SponsorAdmission.positive pos
  have inside (k : Resource) (h : k ∈ affected t q a) :
      k ∈ keys (direct t q m b).charges := by
    rw [direct,QueueRows.contains]
    exact List.mem_flatMap.mpr ⟨x,mem,by rw [eq]; exact h⟩
  exact ⟨inside _ (by simp [affected,found]),fun y h => inside _ (by simp [affected,found,h])⟩

theorem only (mem : k ∈ keys (direct t q m b).charges) :
    ∃ x ∈ components b, ∃ d, t.lookup q.program q.revision x.asset = some d ∧
      (k = .vault q.program x.asset ∨
       ∃ w ∈ SponsorCapacity.keys q d, k = .window q.program x.asset w) := by
  rw [direct,QueueRows.contains,resources] at mem
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
  cases e : t.lookup q.program q.revision x.asset with
  | none => simp [affected,e] at h
  | some d =>
    refine ⟨x,hx,d,e,?_⟩
    simp [affected,e] at h
    grind

theorem exact (mem : k ∈ keys (direct t q m b).charges) :
    cost (direct t q m b).charges k = amount b k := by
  rw [direct,QueueRows.contains] at mem
  rw [direct,QueueRows.read,ite_eq_left mem]

theorem debit (valid : Valid s) (held : reserve s i (direct t q m b) = some u)
    (mem : k ∈ keys (direct t q m b).charges) :
    total u.live k = total s.live k + amount b k ∧ total u.live k ≤ capacity t q m k := by
  exact ⟨by rw [(QueueStore.accounted valid held k).1,exact mem],
    (QueueStore.bounded valid held mem).2⟩

theorem floor {v spent room : Nat} (claimed : 0 < v) (enough : v ≤ remaining room spent) :
    v + spent ≤ room := by
  unfold remaining at enough
  split at enough <;> omega

theorem vault (valid : Valid s) (held : reserve s i (direct t q m b) = some u)
    (pos : 0 < charge b a)
    (found : t.lookup q.program q.revision a = some d) :
    total s.live (.vault q.program a) + charge b a + d.reserve ≤ (m q.program a).vault := by
  obtain ⟨eq,le⟩ := debit valid held (selected m pos found).1
  simp [eq,amount,capacity,found] at le
  exact floor (by omega) le

theorem window (valid : Valid s) (held : reserve s i (direct t q m b) = some u)
    (pos : 0 < charge b a)
    (found : t.lookup q.program q.revision a = some d) (mem : (w,cap) ∈ windows q d) :
    total s.live (.window q.program a w) + charge b a + (m q.program a).spent w ≤ cap := by
  have key := (SponsorCapacity.membership q d w).mpr ⟨cap,mem⟩
  obtain ⟨eq,le⟩ := debit valid held ((selected m pos found).2 _ key)
  simp [eq,amount,capacity,found,ceilings mem] at le
  exact floor (by omega) le

end SoraSwap.QueueSponsor

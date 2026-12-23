/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryWrite

/-! Preservation in actual parent memory from immediately before the
service to immediately after. The footprint includes the reserved
result table and only the bytes of the relocated envelopes. -/
namespace SoraSwap.CodeC10DeliveryFrame
open CodeC10DeliveryPacket (Taken Boundary state boundary)
open CodeC10DeliveryWrite (Published Confined regions result block)
open CodeC10ArgumentHeap (Cursor Owned Output)
open CodeC10Region (Region Store inside)
open CodeC10MemoryPort (Space write writes)
open CodeC10Guest (State Context step action reply adjust commit)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestISA (Action)
open CodeC10DeliverySchema (Kind)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

variable {j : Invocation} {v : Occurrence} {s u : State} {i : Nat} {b : Boundary}
  {c : Cursor} {p : Profile} {ks : List Kind} {xs : List Bytes} {o : Output}

theorem batch {a d : Space} {ws : List Store} (done : writes a ws = some d)
    (old : ∀ w ∈ ws, ¬inside w.range i) : d.mem i = a.mem i := by
  induction ws generalizing a with
  | nil => cases Option.some.inj done; rfl
  | cons w ws ih =>
    obtain ⟨f,h,t⟩ := Option.bind_eq_some_iff.mp done
    rw [ih t (fun x hit => old x (List.mem_cons_of_mem _ hit))]
    unfold write at h
    split at h
    · contradiction
    split at h
    · cases Option.some.inj h
      exact CodeC10WordMemory.untouched w (old w List.mem_cons_self)
    contradiction

theorem adjusted {ctx : Context} {t regs} {a d : Space}
    (ok : adjust ctx t (.service 0xa9) regs a = some d) : d.mem = a.mem := by
  unfold adjust at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,pushed⟩ := ok
    unfold CodeC10MemoryPort.push at pushed
    split at pushed
    · contradiction
    split at pushed
    · cases Option.some.inj pushed; rfl
    contradiction
  · cases Option.some.inj ok; rfl

theorem preserved {ctx : Context} {r} (go : step ctx s = some u)
    (act : action ctx s = some (.service 0xa9))
    (host : reply ctx s (.service 0xa9) = some r)
    (old : ∀ w ∈ r.stores, ¬inside w.range i) :
    u.space.mem i = s.space.mem i := by
  simp only [step,commit,act,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨_,_,_,rfl,_,got,_,sent,_,adj,rfl⟩ := go
  cases Option.some.inj (got.symm.trans host)
  exact (congrFun (adjusted adj) i).trans (batch sent old)

theorem allocation (ok : Published p c b ks xs o) {r : Region}
    (hit : r ∈ List.zipWith block o.words xs) (used : inside r i) :
    Owned o.cursor i ∧ ¬Owned c i := by
  obtain ⟨n,atIndex⟩ := List.mem_iff_getElem?.mp hit
  rw [List.getElem?_zipWith] at atIndex
  split at atIndex
  · rename_i w raw pos rawAt
    cases Option.some.inj atIndex
    obtain ⟨w',same,stored⟩ := ok.layout.copied n raw rawAt
    cases Option.some.inj (same.symm.trans pos)
    have bounds : w.toNat ≤ i ∧ i < w.toNat + raw.length :=
      ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp used).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp used).2⟩
    obtain ⟨new,no,_⟩ := stored.2.2.2.2 (i-w.toNat) (by omega)
    rw [Nat.add_sub_of_le bounds.1] at new no
    exact ⟨new,no⟩
  contradiction

def Unchanged (j : Invocation) (v : Occurrence) (b : Boundary) (xs : List Bytes)
    (c : Cursor) (o : Output) :=
  ∀ s u, state j v.cut = some s → state j (v.cut+1) = some u →
    ∀ i, (∀ r ∈ regions b o.words xs, ¬inside r i) ∨
      (¬inside (result b xs.length) i ∧ (Owned c i ∨ ¬Owned o.cursor i)) →
      u.space.mem i = s.space.mem i

theorem unchanged (atCall : Taken j v b) (ok : Published p c b ks xs o) :
    Unchanged j v b xs c o := by
  obtain ⟨x,r,y,before,act,host,go,after,rfl⟩ := atCall
  intro a d first second i old
  cases Option.some.inj (first.symm.trans before)
  cases Option.some.inj (second.symm.trans after)
  apply preserved go act host
  intro w written touch
  obtain ⟨z,mem,cover⟩ := ok.stores.1 w written
  have hit := CodeC10FrameAccess.subset cover touch
  rcases old with outside|⟨other,prev⟩
  · exact outside z mem hit
  rcases List.mem_cons.mp mem with rfl|copy
  · exact other hit
  obtain ⟨owned,new⟩ := allocation ok copy hit
  exact prev.elim new (fun absent => absent owned)

end SoraSwap.CodeC10DeliveryFrame

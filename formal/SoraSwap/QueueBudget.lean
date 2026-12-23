/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueBacking

/-! Compare residual program limits and signer-specific debits across
both kinds of posting. Direct costs are bounded separately even for an
owner whose balance slot is the custody slot. -/
namespace SoraSwap.QueueBudget

open SigningFiles (Bytes)
open QueueMixed (Entry Step Batch id direct publish)
open QueueStore (Store Valid release)
open QueueRows (total)
open QueueAuthority (key)
open QueueBacking (Covers)
open SponsorCapacity (Window)
open FeeLedger (Layout)

variable {n : Nat}

def allowance (l : Layout n) (a : Bytes) (i : Fin n) : Entry n → Nat
  | .direct x => if l.owner i = x.who then FeeFunding.bucket x.layout a i x.intent.limits else 0
  | .program _ _ => 0

variable {l : Layout n} {ps : List Bytes} {s : Store} {b c : SponsorPayment.Store n}
  {e : Entry n} {xs : List (Entry n)} {r : FeeFunding.Reserve n}

theorem owner (ok : Step l ps s b e c) (a : Bytes) (i : Fin n) :
    direct a i e ≤ allowance l a i e := by
  cases ok with
  | program => exact Nat.le_refl _
  | direct paid =>
    rw [direct,allowance]
    split
    · obtain ⟨held,signed⟩ := QueuePayers.ceilings paid a i
      exact Nat.le_trans held signed
    · rename_i away
      rw [QueuePayers.payer paid a i away]
      exact Nat.le_refl _

theorem authorized (ok : Batch l ps s b xs c) (valid : Valid s) (a : Bytes) (i : Fin n) :
    (xs.map (direct a i)).sum ≤ (xs.map (allowance l a i)).sum ∧
    total (publish s xs).live (key a i) + (xs.map (direct a i)).sum ≤ total s.live (key a i) := by
  induction ok with
  | nil => simp [publish,QueueLifecycle.clear]
  | @cons s b mid c e xs step _ ih =>
    obtain ⟨signed,held⟩ := ih (QueueStore.released valid _)
    have first := QueueMixed.bound step a i
    have actual := owner step a i
    have same := (QueueStore.returned valid (QueueMixed.lookup step) (key a i)).1
    rw [show publish s (e :: xs) = publish (release s (id e)) xs from rfl]
    simp only [List.map_cons,List.sum_cons]
    omega

theorem step (ok : Step l ps s b e c) (valid : Valid s) (p a : Bytes) (w : Window) :
    total (release s (id e)).live (.vault p a) + (b.book p a).vault ≤
      total s.live (.vault p a) + (c.book p a).vault ∧
    total (release s (id e)).live (.window p a w) + (c.book p a).spent w ≤
      total s.live (.window p a w) + (b.book p a).spent w := by
  cases ok with
  | direct =>
    exact ⟨Nat.add_le_add_right (QueueLifecycle.decreases valid _ _) _,
      Nat.add_le_add_right (QueueLifecycle.decreases valid _ _) _⟩
  | @program j x _ link posted =>
    have batch : QueuePublication.Batch l ps s b [(j,x)] c :=
      .cons link posted (.nil _ _)
    exact QueuePublication.residual batch valid p a w

theorem residual (ok : Batch l ps s b xs c) (valid : Valid s) (p a : Bytes) (w : Window) :
    total (publish s xs).live (.vault p a) + (b.book p a).vault ≤
      total s.live (.vault p a) + (c.book p a).vault ∧
    total (publish s xs).live (.window p a w) + (c.book p a).spent w ≤
      total s.live (.window p a w) + (b.book p a).spent w := by
  induction ok with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @cons s b mid c e xs h _ ih =>
    have first := step h valid p a w
    have tail := ih (QueueStore.released valid _)
    rw [show publish s (e :: xs) = publish (release s (id e)) xs from rfl]
    omega

theorem obligations (ok : Batch l ps s b xs c) (valid : Valid s) (unique : ps.Nodup)
    (start : Covers l ps s b r) {a : Bytes} {floor : Bytes → Bytes → Nat}
    (claims : QueuePool.covered ps s floor b a) :
    QueuePool.covered ps (publish s xs) floor c a ∧
    total (publish s xs).live (key a l.gasPayer) +
      QueuePool.demand ps (publish s xs) floor a + r a l.gasPayer ≤ SponsorPool.held l c a := by
  have remaining : QueuePool.covered ps (publish s xs) floor c a := by
    intro p mem
    have before := claims p mem
    have delta := (residual ok valid p a (.block 0)).1
    omega
  have after := QueueBacking.preserved ok valid unique start a l.gasPayer
  simp only [QueueBacking.required,QueueBacking.programs,ite_true] at after
  have enough := QueuePool.claims remaining
  unfold SponsorPool.held
  exact ⟨remaining,by omega⟩

end SoraSwap.QueueBudget

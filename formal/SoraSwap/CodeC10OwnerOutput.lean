/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerMachine

/-! Trace an OUTPUT byte to a unique instruction and store index.
The cursor may jump over bytes. An unwritten byte retains its initial
value even behind the cursor. An actual store may itself write zero. -/
namespace SoraSwap.CodeC10OwnerOutput
open CodeC10Region (Store Memory inside)
open CodeC10OwnerMap (Map Valid)
open CodeC10OwnerCursor (capacity output located prior future)
open CodeC10OwnerBatch (record check)
open CodeC10OwnerMachine (Limits Stage layout execute step)
open CodeC10MemoryPort (Space write writes)
open CodeC10Guest (Context action commit)
open CodeC10OwnerPort (respond)
open CodeC10GuestISA (Reply)
open CodeC10Image (Root)
open CodeC10ControlStep (Bank)

variable {x : Map} {c k i j n t : Nat} {p q : Space} {ws : List Store} {w : Store}
  {g : Context} {cfg : Limits} {r : Root} {b : Bank} {m : Memory} {s u v : Stage}

def Hit (ws : List Store) (i j : Nat) (w : Store) :=
  ws[j]? = some w ∧ inside w.range i

theorem committedByte (go : write p w = some q) (i : Nat) :
    q.mem i = if inside w.range i then w.byteAt (i - w.range.start) else p.mem i := by
  unfold write at go
  split at go
  · contradiction
  · split at go
    · cases Option.some.inj go
      rfl
    · contradiction

theorem noHit (go : writes p ws = some q) (absent : ∀ j w, ¬Hit ws i j w) :
    q.mem i = p.mem i := by
  induction ws generalizing p with
  | nil => cases Option.some.inj go; rfl
  | cons a ws ih =>
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp go
    have tail : ∀ j w, ¬Hit ws i j w := fun j w h => absent (j+1) w h
    have miss : ¬inside a.range i := fun hit => absent 0 a ⟨rfl,hit⟩
    rw [ih rest tail,committedByte first,ite_eq_right miss]

private theorem covers (valid : Valid x) (cell : inside output i)
    (go : record x c w.range = some k) (hit : inside w.range i) :
    located w.range ∧ 0x210000+c ≤ w.range.start ∧ w.range.stop ≤ 0x210000+k := by
  unfold record at go
  split at go
  · rename_i permitted
    simp [output,inside] at cell
    have zone := (CodeC10OwnerBatch.stored valid permitted hit).2
      (of_decide_eq_true cell.1) (of_decide_eq_true cell.2)
    exact ⟨zone,CodeC10OwnerCursor.placed zone go⟩
  · contradiction

structure Applied (ws : List Store) (c k i j : Nat) (w : Store) (mem : Memory) : Prop where
  zone : located w.range
  lower : 0x210000+c ≤ w.range.start
  upper : w.range.stop ≤ 0x210000+k
  value : mem i = w.byteAt (i - w.range.start)
  unique : ∀ j' w', Hit ws i j' w' → j = j' ∧ w = w'

theorem batch (valid : Valid x) (small : c ≤ capacity) (cell : inside output i)
    (move : check x c ws = some k) (go : writes p ws = some q) (found : Hit ws i j w) :
    Applied ws c k i j w q.mem := by
  induction ws generalizing p c j w with
  | nil => simp [Hit] at found
  | cons a ws ih =>
    obtain ⟨l,one,tail⟩ := Option.bind_eq_some_iff.mp move
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp go
    have left := CodeC10OwnerBatch.written valid small one first
    have right := CodeC10OwnerBatch.batch valid left.bounded tail rest
    cases j with
    | zero =>
      obtain ⟨pos,hit⟩ := found
      cases Option.some.inj pos
      obtain ⟨zone,lo,hi⟩ := covers valid cell one hit
      have protectedByte : prior l i := by
        simp [inside] at hit
        unfold prior
        omega
      refine ⟨zone,lo,Nat.le_trans hi (Nat.add_le_add_left right.monotone _),?_,?_⟩
      · rw [← right.same i (.inr (.inl protectedByte)),committedByte first,ite_eq_left hit]
      · intro j w other
        cases j with
        | zero => exact ⟨rfl,Option.some.inj other.1⟩
        | succ j =>
          have later := ih left.bounded tail rest (show Hit ws i j w from other)
          have next := later.lower
          have also := other.2
          simp [inside] at also
          unfold prior at protectedByte
          omega
    | succ j =>
      have later := ih left.bounded tail rest (show Hit ws i j w from found)
      refine ⟨later.zone,Nat.le_trans (Nat.add_le_add_left left.monotone _) later.lower,
        later.upper,later.value,?_⟩
      intro h y other
      cases h with
      | zero =>
        cases Option.some.inj other.1
        have early := (covers valid cell one other.2).2.2
        have now := later.lower
        have hit := found.2
        have prev := other.2
        simp [inside] at hit prev
        omega
      | succ h =>
        obtain ⟨eq,same⟩ := later.unique h y other
        exact ⟨congrArg Nat.succ eq,same⟩

/-- The indicated store is in the actual reply at the indicated successful
instruction. Both indices start at zero. The instruction count precedes
the step, and store indices follow execution order within the reply. -/
def Source (cfg : Limits) (g : Context) (r : Root) (b : Bank) (m : Memory)
    (i t j : Nat) (w : Store) :=
  ∃ s v a res,
    execute cfg g r b m t = some s ∧ execute cfg g r b m (t+1) = some v ∧
    step (layout cfg g) g s = some v ∧ action g s.guest = some a ∧
    respond (layout cfg g) g s.guest a = some res ∧ Hit res.stores i j w

private theorem applied (cell : inside output i)
    (start : execute cfg g r b m t = some s) (go : step (layout cfg g) g s = some v)
    {a : CodeC10GuestISA.Action} {res : Reply}
    (op : action g s.guest = some a) (reply : respond (layout cfg g) g s.guest a = some res)
    (found : Hit res.stores i j w) :
    Applied res.stores s.cursor v.cursor i j w v.guest.space.mem := by
  obtain ⟨_,_,ready,_⟩ := CodeC10OwnerMachine.started start
  obtain ⟨_,_,_,_,inst,answered,moved,done⟩ := CodeC10OwnerMachine.checked go
  cases Option.some.inj (op.symm.trans inst)
  cases Option.some.inj (reply.symm.trans answered)
  simp only [commit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
  obtain ⟨_,written,_,adjusted,eq⟩ := done
  rw [← eq,← CodeC10OwnerBatch.adjusted adjusted]
  exact batch ready.2.1 (CodeC10OwnerMachine.progress start).bounded cell moved written found

variable {t' j' : Nat} {w' : Store}

/-- No other instruction, or other store of the same instruction,
can cover this OUTPUT byte in the same execution. -/
theorem unique (cell : inside output i) (left : Source cfg g r b m i t j w)
    (right : Source cfg g r b m i t' j' w') : t = t' ∧ j = j' ∧ w = w' := by
  obtain ⟨s,v,a,res,start,last,stepA,op,reply,here⟩ := left
  obtain ⟨s',v',a',res',start',last',stepB,op',reply',there⟩ := right
  have first := applied cell start stepA op reply here
  have second := applied cell start' stepB op' reply' there
  have eq : t = t' := by
    obtain ⟨_,lo,hi,_,_⟩ := first
    obtain ⟨_,lo',hi',_,_⟩ := second
    have h := here.2
    have h' := there.2
    simp [inside] at h h'
    rcases Nat.lt_trichotomy t t' with before|same|after
    · have mid := (CodeC10OwnerMachine.interval start' last before).monotone
      omega
    · exact same
    · have mid := (CodeC10OwnerMachine.interval start last' after).monotone
      omega
  subst t'
  cases Option.some.inj (start.symm.trans start')
  cases Option.some.inj (op.symm.trans op')
  cases Option.some.inj (reply.symm.trans reply')
  exact ⟨rfl,first.unique _ _ there⟩

/-- Store extent, exact byte and persistence through the selected
prefix. All of the store lies between that step's two cursors. -/
theorem persisted (go : execute cfg g r b m n = some u) (cell : inside output i)
    (live : t < n) (written : Source cfg g r b m i t j w) :
    located w.range ∧ prior u.cursor i ∧
    u.guest.space.mem i = w.byteAt (i - w.range.start) ∧
    ∃ s v, execute cfg g r b m t = some s ∧ execute cfg g r b m (t+1) = some v ∧
      0x210000+s.cursor ≤ w.range.start ∧ w.range.stop ≤ 0x210000+v.cursor ∧
      v.cursor ≤ u.cursor := by
  obtain ⟨s,v,_,_,start,last,move,op,reply,hit⟩ := written
  have effect := applied cell start move op reply hit
  have later := CodeC10OwnerMachine.interval go last live
  have old : prior v.cursor i := by
    have close := effect.upper
    have covered := hit.2
    simp [inside] at covered
    have first : 0x210000 ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp cell).1
    unfold prior
    omega
  exact ⟨effect.zone,CodeC10OwnerCursor.earlier old later.monotone,
    (later.same _ (.inr (.inl old))).symm.trans effect.value,
    s,v,start,last,effect.lower,effect.upper,later.monotone⟩

def Unwritten (cfg : Limits) (g : Context) (r : Root) (b : Bank) (m : Memory) (n i : Nat) :=
  ∀ t, t < n → ∀ j w, ¬ Source cfg g r b m i t j w

/-- This also covers bytes skipped by a cursor jump. -/
theorem retained (go : execute cfg g r b m n = some u)
    (miss : Unwritten cfg g r b m n i) : u.guest.space.mem i = m i := by
  induction n generalizing u with
  | zero =>
    obtain ⟨_,_,_,ran⟩ := CodeC10OwnerMachine.started go
    cases Option.some.inj ran
    rfl
  | succ n ih =>
    obtain ⟨s,v,start,last,move⟩ := CodeC10OwnerMachine.atStep go (Nat.lt_succ_self n)
    cases Option.some.inj (go.symm.trans last)
    have old := ih start (fun t lt => miss t (Nat.lt_succ_of_lt lt))
    obtain ⟨_,a,res,_,op,reply,_,done⟩ := CodeC10OwnerMachine.checked move
    have no : ∀ j w, ¬Hit res.stores i j w := by
      intro j w hit
      exact miss n (Nat.lt_succ_self n) j w ⟨s,u,a,res,start,go,move,op,reply,hit⟩
    simp only [commit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨_,written,_,adjusted,eq⟩ := done
    rw [← eq,← CodeC10OwnerBatch.adjusted adjusted,noHit written no,old]

def Cleared (m : Memory) := ∀ i, inside output i → m i = 0

/-- The cases are disjoint by provenance, including explicit writes
of zero. This describes the separate OUTPUT region. -/
theorem origin (go : execute cfg g r b m n = some u) (clear : Cleared m)
    (cell : inside output i) :
    (Unwritten cfg g r b m n i ∧ u.guest.space.mem i = 0) ∨
    ∃ t j w, t < n ∧ Source cfg g r b m i t j w ∧ located w.range ∧ prior u.cursor i ∧
      u.guest.space.mem i = w.byteAt (i - w.range.start) ∧
      ∀ t' j' w', Source cfg g r b m i t' j' w' → t = t' ∧ j = j' ∧ w = w' := by
  by_cases seen : ∃ t j w, t < n ∧ Source cfg g r b m i t j w
  · obtain ⟨t,j,w,live,found⟩ := seen
    obtain ⟨zone,old,value,_⟩ := persisted go cell live found
    exact .inr ⟨t,j,w,live,found,zone,old,value,fun _ _ _ => unique cell found⟩
  · have absent : Unwritten cfg g r b m n i :=
      fun t live j w hit => seen ⟨t,j,w,live,hit⟩
    exact .inl ⟨absent,(retained go absent).trans (clear i cell)⟩

/-- To certify a gap behind the cursor it suffices to inspect the one
reply that moved the cursor past the byte. No earlier or later reply
could have touched it. Empty forward writes are allowed. -/
theorem skipped (go : execute cfg g r b m n = some u) (clear : Cleared m)
    (start : execute cfg g r b m t = some s)
    (last : execute cfg g r b m (t+1) = some v)
    (before : future s.cursor i) (after : prior v.cursor i)
    (gap : ∀ j w, ¬ Source cfg g r b m i t j w) :
    Unwritten cfg g r b m n i ∧ u.guest.space.mem i = 0 := by
  have cell : inside output i := Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true after.1,decide_eq_true before.2⟩
  have absent : Unwritten cfg g r b m n i := by
    intro other _ j w source
    rcases Nat.lt_trichotomy other t with earlier|same|later
    · obtain ⟨_,old,_,_⟩ := persisted start cell earlier source
      unfold prior at old
      unfold future at before
      omega
    · exact gap j w (same ▸ source)
    · obtain ⟨q,_,_,_,atOther,_,moved,op,answer,hit⟩ := source
      have bound := (applied cell atOther moved op answer hit).lower
      have mono := (CodeC10OwnerMachine.interval atOther last later).monotone
      have covered := hit.2
      simp [inside] at covered
      unfold prior at after
      omega
  exact ⟨absent,(retained go absent).trans (clear _ cell)⟩

theorem tail (go : execute cfg g r b m n = some u) (clear : Cleared m)
    (unused : future u.cursor i) : u.guest.space.mem i = 0 := by
  have cell : inside output i :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) unused.1),
      decide_eq_true unused.2⟩
  exact ((CodeC10OwnerMachine.progress go).same i (.inr (.inr unused))).symm.trans (clear _ cell)

end SoraSwap.CodeC10OwnerOutput

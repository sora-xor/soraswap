/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerAgree

/-! Lockstep with arbitrary changes to unaddressable gaps, old stack
bytes and the original result table. Covers the masked host port,
aligned loads, complete byte copies and the output cursor. -/
namespace SoraSwap.CodeC10OwnerIsolation
open CodeC10OwnerMachine (Limits Stage layout Ready step run execute result)
open CodeC10OwnerMap (Map Valid allow)
open CodeC10OwnerPort (respond)
open CodeC10MemoryPort (Space Mirrors chain)
open CodeC10Region (Memory Store Region inside)
open CodeC10FrameAccess (Frame floor)
open CodeC10Guest (Context State current setup initial advance action commit adjust release)
open CodeC10GuestISA (Action Reply)
open CodeC10ByteTrace (Trail)
open CodeC10ControlStep (Bank)
open CodeC10Image (Root)

def Fresh (x : Map) (d : Frame) (m l : Memory) :=
  ∀ i, allow x ⟨i,i+1⟩ false → i < floor → ¬inside d.results i → m i = l i

structure Related (x : Map) (s u : State) : Prop where
  trail : s.trail = u.trail
  regs : s.regs = u.regs
  space : CodeC10OwnerAgree.Same x s.space u.space
  ordinal : s.ordinal = u.ordinal

def Same (x : Map) (p q : Stage) := Related x p.guest q.guest ∧ p.cursor = q.cursor

variable {x : Map} {s u : State} {p q : Stage} {v w : Space}
  {c : Context} {cfg : Limits} {b : Bank} {r : Root} {m l : Memory} {n : Nat} {d : Frame}
  {t : Trail} {a : Action}

theorem Fresh.symm (h : Fresh x d m l) : Fresh x d l m :=
  fun i can low other => (h i can low other).symm

theorem Same.symm (h : Same x p q) : Same x q p :=
  ⟨⟨h.1.trail.symm,h.1.regs.symm,h.1.space.symm,h.1.ordinal.symm⟩,h.2.symm⟩

theorem start (init : setup c r b = some d) (ready : Ready cfg c d)
    (h : Fresh (layout cfg c) d m l) :
    Related (layout cfg c) (initial c r b m d) (initial c r b l d) := by
  have agree : ∀ i, i < floor → ¬inside d.results i →
      m i = CodeC10OwnerAgree.choose (layout cfg c) m l i := by
    intro i low free
    unfold CodeC10OwnerAgree.choose
    split
    · exact h i (by assumption) low free
    · rfl
  refine ⟨rfl,rfl,⟨rfl,CodeC10MemoryView.first agree ?_,?_⟩,rfl⟩
  · intro i arg
    have apart := (CodeC10FrameAccess.initial (CodeC10Guest.admitted init).2.1).2.2
    apply agree
    · have hi := ready.separate.1
      simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at arg
      omega
    · exact CodeC10FrameAccess.disjoint apart arg
  · intro slot mem st hit
    obtain rfl := List.mem_singleton.mp mem
    cases hit

theorem adjusted (eq : CodeC10OwnerAgree.Same x v w) :
    Mirrors (CodeC10OwnerAgree.Same x) (adjust c t a b v) (adjust c t a b w) := by
  unfold adjust
  cases t.link with
  | none =>
    cases a with
    | leave => exact CodeC10OwnerAgree.leave eq b
    | _ => exact fun _ e => ⟨w,rfl,by cases Option.some.inj e; exact eq⟩
  | some _ =>
    intro out pass
    simp only [bind,Option.bind_eq_some_iff] at pass
    obtain ⟨i,idx,f,found,done⟩ := pass
    obtain ⟨y,entered,rel⟩ := CodeC10OwnerAgree.enter eq f (CodeC10Guest.top c.gas) out done
    exact ⟨y,Option.bind_eq_some_iff.mpr ⟨i,idx,Option.bind_eq_some_iff.mpr ⟨f,found,entered⟩⟩,rel⟩

theorem bank (eq : Related x s u) : current s = current u := by
  rw [current,current,eq.trail,eq.regs]

theorem committed (eq : Related x s u) (res : Reply) :
    Mirrors (Related x) (commit c s t a res) (commit c u t a res) := by
  unfold commit
  rw [bank eq,eq.ordinal]
  apply chain (CodeC10OwnerAgree.batch eq.space res.stores)
  intro left right rel
  apply chain (adjusted rel)
  intro _ _ next out seen
  cases Option.some.inj seen
  exact ⟨_,rfl,⟨rfl,rfl,next,rfl⟩⟩

theorem lockstep (ok : Valid x) (eq : Same x p q) :
    Mirrors (Same x) (step x c p) (step x c q) := by
  have next : advance c p.guest = advance c q.guest := by
    rw [advance,advance,eq.1.trail,bank eq.1]
  have inst : action c p.guest = action c q.guest := by
    rw [action,action,eq.1.trail]
  obtain ⟨bytes,words,_⟩ := CodeC10OwnerAgree.ports ok eq.1.space
  have response : respond x c p.guest = respond x c q.guest := by
    rw [respond,respond,bank eq.1,eq.1.ordinal,bytes,words]
  unfold step
  rw [next,inst,response,eq.2]
  intro out go
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go ⊢
  obtain ⟨t,dest,act,hit,res,h,k,moved,y,done,rfl⟩ := go
  obtain ⟨z,other,same⟩ := committed eq.1 res y done
  exact ⟨⟨z,k⟩,⟨t,dest,act,hit,res,h,k,moved,z,other,rfl⟩,same,rfl⟩

theorem follows (ok : Valid x) (eq : Same x p q) :
    Mirrors (Same x) (run x c n p) (run x c n q) := by
  induction n generalizing p q with
  | zero =>
    intro out pass
    cases Option.some.inj pass
    exact ⟨_,rfl,eq⟩
  | succ _ ih =>
    rw [run,run]
    exact chain (lockstep ok eq) (fun _ _ => ih)

theorem paired (init : setup c r b = some d) (h : Fresh (layout cfg c) d m l) :
    Mirrors (Same (layout cfg c)) (execute cfg c r b m n) (execute cfg c r b l n) := by
  intro out go
  obtain ⟨_,other,ready,ran⟩ := CodeC10OwnerMachine.started go
  cases Option.some.inj (other.symm.trans init)
  obtain ⟨v,seen,rel⟩ := follows (p := ⟨initial c r b m d,0⟩)
    (q := ⟨initial c r b l d,0⟩) ready.2.1 ⟨start other ready h,rfl⟩ out ran
  exact ⟨v,by simp [execute,other,guard,ready,seen],rel⟩

theorem returned (eq : Related x s u) : release c d s = release c d u := by
  have logged := eq.space.logged
  unfold release
  rw [← eq.space.frames,← eq.regs,← eq.trail]
  cases parts : s.space.frames with
  | nil => rfl
  | cons slot fs =>
    cases fs with
    | cons _ _ => rfl
    | nil =>
      simp only
      split
      · rename_i ok
        obtain ⟨rfl,pass⟩ := ok
        rw [CodeC10FrameReturn.close] at pass
        split at pass <;> try contradiction
        rename_i h
        rw [parts] at logged
        exact congrArg some (CodeC10MemoryView.packet (logged.output h.2))
      · rfl

structure View where
  trail : Trail
  regs : Bank
  ordinal : Nat
  cursor : Nat
  byte : CodeC10MemoryPort.ReadPort
  word : Nat → Option CodeC10BytePC.Word
  copy : Region → Option (List CodeC10Bitmap.Byte)
  result : Option Store

def observe (x : Map) (c : Context) (d : Frame) (p : Stage) : View :=
  let s := p.guest
  ⟨s.trail,current s,s.ordinal,p.cursor,CodeC10OwnerPort.byte x s.space,
    CodeC10OwnerPort.word x s.space,CodeC10OwnerPort.copy x s.space,release c d s⟩

theorem equal (ok : Valid x) (eq : Same x p q) :
    observe x c d p = observe x c d q := by
  obtain ⟨one,words,copy⟩ := CodeC10OwnerAgree.ports ok eq.1.space
  simp only [observe,eq.1.trail,bank eq.1,eq.1.ordinal,eq.2,one,words,copy,returned eq.1]

theorem hidden (init : setup c r b = some d) (h : Fresh (layout cfg c) d m l) (n : Nat) :
    (execute cfg c r b m n).map (observe (layout cfg c) c d) =
      (execute cfg c r b l n).map (observe (layout cfg c) c d) := by
  by_cases ready : Ready cfg c d
  · exact CodeC10GuestPrivacy.project (paired init h) (paired init h.symm)
      (fun _ _ rel => equal ready.2.1 rel)
  · simp [execute,init,guard,ready]; rfl

theorem result_eq (init : setup c r b = some d) (h : Fresh (layout cfg c) d m l) (n : Nat) :
    result cfg c r b m n = result cfg c r b l n := by
  have eq := congrArg (fun z : Option View => z.bind View.result) (hidden init h n)
  simpa only [result,init,bind,Option.bind_some,Option.bind_map,Function.comp_def,observe] using eq

end SoraSwap.CodeC10OwnerIsolation

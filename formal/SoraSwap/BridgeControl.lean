/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ByteTrace

/-! Verify the set of words reachable from finalize_inbound when the
home and same-vault predicates take the retirement branches. Calls push
their actual continuations. Every other branch keeps both successors. -/
namespace SoraSwap.BridgeControl
open CodeFlow (Text State edges demand need)
open CodeC10Control (instruction)
open CodeC10Image (File Root Certified text raw)
open CodeC10BytePC (address)
open CodeC10ByteTrace (Trail Path beginAt bank extend replayFrom)
open CodeC10ControlStep (Bank tick lift)

def cut (inst : CodeFlow.Inst) (i j : Nat) :=
  match inst with
  | .branch _ => (i == 1772 && j == 1890) || (i == 1822 && j == 1823)
  | _ => false

def inside (t : Text) (bits i : Nat) := i < t.size && bits.testBit i

def checkAt (t : Text) (bits i : Nat) :=
  let op := instruction t i
  !inside t bits i || (demand op == 0 &&
    (edges i op).all (fun j => inside t bits j || cut op i j))

def scan (t : Text) (bits : Nat) : Nat → Nat → Bool
  | 0,i => checkAt t bits i
  | d+1,i => scan t bits d i && scan t bits d (i + (1 <<< d))

def check (f : File) (bits : Nat) :=
  (text f).size ≤ 8192 && inside (text f) bits 1616 &&
    decide (CodeC10Word.decode (raw f 1772) = some (.branch 0x40 10 0 118)) &&
    decide (CodeC10Word.decode (raw f 1822) = some (.branch 0x40 17 0 10)) &&
    scan (text f) bits 13 0

def Safe (t : Text) (bits : Nat) (s : State) :=
  inside t bits s.pc = true ∧ ∀ i ∈ s.stack, inside t bits i = true

variable {f : File} {t : Text} {bits i d pos j : Nat} {s u : State}
    {r : Root} {rs : List Root} {trail next last : Trail} {b : Bank} {bs : List Bank}
    {prior : List Nat}

theorem covers (ok : scan t bits d pos = true) (lo : pos ≤ i)
    (hi : i < pos + (1 <<< d)) : checkAt t bits i = true := by
  induction d generalizing pos with
  | zero =>
    have eq : i = pos := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst i
    exact ok
  | succ d ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : i < pos + (1 <<< d)
    · exact ih left lo side
    · exact ih right (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem active (ok : check f bits = true) (here : inside (text f) bits i = true) :
    demand (instruction (text f) i) = 0 ∧ ∀ j ∈ edges i (instruction (text f) i),
      inside (text f) bits j = true ∨ cut (instruction (text f) i) i j = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have live := of_decide_eq_true (Bool.and_eq_true_iff.mp here).1
  have h := covers ok.2 (Nat.zero_le i) (Nat.lt_of_lt_of_le live ok.1.1.1.1)
  simpa only [checkAt,here,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,Bool.or_eq_true] using h

theorem preserves (ok : check f bits = true) (h : Safe (text f) bits s)
    (edge : CodeC10Flow.Step (text f) s u)
    (valid : cut (instruction (text f) s.pc) s.pc u.pc = false) :
    Safe (text f) bits u := by
  cases edge with
  | ordinary _ goes =>
    exact ⟨((active ok h.1).2 _ goes).resolve_right (by simp_all),h.2⟩
  | enter call =>
    have branches := (active ok h.1).2
    simp only [call,edges,cut,Bool.false_eq_true,or_false] at branches
    refine ⟨branches _ List.mem_cons_self,?_⟩
    intro j member
    rcases List.mem_cons.mp member with rfl | old
    · exact branches _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact h.2 j old
  | leave _ =>
    exact ⟨h.2 _ List.mem_cons_self,fun _ mem => h.2 _ (List.mem_cons_of_mem _ mem)⟩

-- These two register observations are the explicit data premise. No
-- register values are inferred from the supplied local settlement call.
def observed (f : File) (t : Trail) (b : Bank) :=
  (t.frame.pc != address f 1772 || b 10 != 0) &&
  (t.frame.pc != address f 1822 || b 17 == 0)

def monitor (f : File) : Trail → List Bank → Option Trail
  | t,[] => some t
  | t,b :: bs => if observed f t b then
      (extend t (tick f t.frame (bank t b))).bind fun next => monitor f next bs
    else none

theorem original (pass : monitor f trail bs = some last) :
    replayFrom f trail bs = some last := by
  induction bs generalizing trail with
  | nil => exact pass
  | cons b bs ih =>
    rw [monitor] at pass
    split at pass
    · obtain ⟨mid,go,rest⟩ := Option.bind_eq_some_iff.mp pass
      exact Option.bind_eq_some_iff.mpr ⟨mid,go,ih rest⟩
    contradiction

theorem follow (ok : check f bits = true) (cert : Certified f rs)
    (live : s.pc < (text f).size) (before : trail.frame = lift f s)
    (after : next.frame = lift f u) (seen : observed f trail b = true)
    (go : extend trail (tick f trail.frame (bank trail b)) = some next) :
    cut (instruction (text f) s.pc) s.pc u.pc = false := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [CodeC10ControlStep.tick,before,CodeC10ControlStep.fetched cert live] at go
  simp only [observed,Bool.and_eq_true,before,lift] at seen
  by_cases home : s.pc = 1772
  · have high : b 10 ≠ 0#64 := by simpa [home] using seen.1
    rw [home,ok.1.1.2] at go
    simp [CodeC10ControlStep.execute,CodeC10ControlStep.vote,CodeC10ControlStep.taken,
      CodeC10ControlStep.read,bank,high,CodeC10ControlStep.fall,extend] at go
    have pc := congrArg (fun a : Trail => a.frame.pc) go
    rw [after] at pc
    simp only [lift,home] at pc
    have pc := (CodeC10BytePC.plusFour f 1772).symm.trans pc
    have diff : u.pc ≠ 1890 := by
      intro eq
      rw [eq] at pc
      have clash := congrArg BitVec.toNat pc
      simp only [address,BitVec.toNat_ofNat] at clash
      omega
    unfold cut
    split <;> simp [home,diff]
  by_cases vault : s.pc = 1822
  · have zero : b 17 = 0 := by simpa [vault] using seen.2
    rw [vault,ok.1.2] at go
    simp [CodeC10ControlStep.execute,CodeC10ControlStep.vote,CodeC10ControlStep.taken,
      CodeC10ControlStep.read,bank,zero,extend] at go
    have pc := congrArg (fun a : Trail => a.frame.pc) go
    rw [after] at pc
    simp only [lift,vault,CodeC10BytePC.displacement (i := 1822) (j := 1832)
      (delta := 10) (by decide)] at pc
    have diff : u.pc ≠ 1823 := by
      intro eq
      rw [eq] at pc
      have clash := congrArg BitVec.toNat pc
      simp only [address,BitVec.toNat_ofNat] at clash
      omega
    unfold cut
    split <;> simp [vault,diff]
  unfold cut
  split <;> simp [home,vault]

theorem monitored (ok : check f bits = true) (cert : Certified f rs)
    (root : r ∈ rs) (path : Path f r trail s prior)
    (safe : Safe (text f) bits s) (past : ∀ i ∈ prior, inside (text f) bits i = true)
    (pass : monitor f trail bs = some last) :
    ∃ u history, Path f r last u history ∧
      ∀ i ∈ u.pc :: history, inside (text f) bits i = true := by
  induction bs generalizing trail s prior with
  | nil =>
    simp [monitor] at pass
    subst last
    exact ⟨_,_,path,fun i mem => (List.mem_cons.mp mem).elim
      (fun eq => eq.symm ▸ safe.1) (past i)⟩
  | cons b bs ih =>
    rw [monitor] at pass
    split at pass
    · rename_i seen
      obtain ⟨mid,go,tail⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨next,edge,moved⟩ := CodeC10ByteTrace.continues cert root path go
      have live := of_decide_eq_true (Bool.and_eq_true_iff.mp safe.1).1
      have legal := follow ok cert live path.frame moved.frame seen go
      apply ih moved (preserves ok safe edge legal) _ tail
      intro i mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact safe.1
      · exact past _ old
    contradiction

def NoPayment (f : File) (r : Root) (bs : List Bank) (last : Trail) :=
  CodeC10ByteTrace.replay f r bs = some last ∧
  ∃ s prior, Path f r last s prior ∧
    ∀ i ∈ s.pc :: prior, ∀ id, instruction (text f) i = .host id →
      id ≠ 0x2c ∧ id ≠ 0x22 ∧ id ≠ 0x23 ∧ id ≠ 0x20 ∧ id ≠ 0xa9

theorem noPayment (ok : check f bits = true) (cert : Certified f rs)
    (root : r ∈ rs) (entry : r.address / 4 = 1616)
    (pass : monitor f (beginAt f r) bs = some last) :
    NoPayment f r bs last := by
  have initial : Safe (text f) bits ⟨r.address / 4,[]⟩ := by
    have good := ok
    simp only [check,Bool.and_eq_true] at good
    exact ⟨entry.symm ▸ good.1.1.1.2,by simp⟩
  obtain ⟨state,prior,path,all⟩ :=
    monitored ok cert root (CodeC10ByteTrace.start cert root) initial (by simp) pass
  refine ⟨original pass,_,_,path,?_⟩
  intro pc mem id host
  have empty := (active ok (all pc mem)).1
  rw [host] at empty
  simp [demand,need] at empty
  grind

end SoraSwap.BridgeControl

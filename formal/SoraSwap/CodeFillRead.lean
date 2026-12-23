/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillImage

/-!
Read ActiveBin and the list header, run the branch and field loads,
then carry the actual loop registers through to the increment. Every
word comes from the captured slice. The cursor store at the exit must
be executed before returning to the payment continuation.
-/
namespace SoraSwap.CodeFillRead
open CodeFillBlocks (Loop expected)
open FillReader (Ready Reg decode get signed parse reads run)
open FillHeap (Allocated Heap fields)
open SwapExecution (Write)

def opened (a : Loop) : Bool :=
  let state := {FillPayments.initial with
    pc := 6796
    regs := fun i => if i = 6 then .data .fills else FillPayments.initial.regs i}
  match a.readCursor.foldlM (fun s w => FillEntry.plain s w [] false false) state with
  | none => false
  | some s => decide (s.pc = 6802 ∧ s.regs 21 = .data .active ∧ s.regs 6 = .data .fills ∧
      s.regs 31 = .addr 80 ∧ s.effects = [] ∧ s.savedCursor = false)

def closed (a : Loop) : Bool :=
  let c := FillPayments.Conditions.mk false false false false false
  match a.publish.foldlM (fun s w => FillPayments.move s w c) FillPayments.initial with
  | none => false
  | some s => decide (s.pc = 6881 ∧ s.savedCursor = true ∧ s.effects = [] ∧ s.regs 31 = .addr 80)

def start (a : Loop) (m : Heap) (r : Reg) : Option Reg := do
  guard (opened a)
  let st ← (a.count.mapM decode).bind (run m r)
  let .field .active ← FillPosting.save a.initial 6806 21 .active | none
  return st.regs

def branch (a : Loop) (r : Reg) : Option Int := do
  let [.bge x y d] ← a.branch.mapM decode | none
  let .raw index := get r x | none
  let .raw size := get r y | none
  if signed index ≥ signed size then some (6808 + d) else some 6809

def load (a : Loop) (m : Heap) (r : Reg) : Option (Reg × List Nat × Write) := do
  let st ← (a.load.mapM decode).bind (run m r)
  return (st.regs,st.reads,← parse st.regs)

def advance (a : Loop) (m : Heap) (r : Reg) : Option Reg := do
  let next ← (a.bump.mapM decode).bind (run m r)
  let .field .key ← FillPosting.save a.save 6869 7 .key | none
  let .jump delta ← decode a.jump | none
  if 6871 + delta = 6808 then some next.regs else none

variable {m : Heap} {b i n : Nat} {r : Reg}

theorem cursor : opened expected = true ∧ closed expected = true := by decide +kernel

theorem initial (ptr : r 6 = .raw b) (cnt : m b = .raw n) :
    ∃ t, start expected m r = some t ∧ Ready t b 0 n := by
  obtain ⟨st,init,_,zero,one,len,addr⟩ := FillReader.initialized ptr cnt
  refine ⟨_,?_,zero,one,len,addr⟩
  rw [start,cursor.1]
  simp only [guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  rw [expected,init,Option.bind_some,FillPosting.saves.1]
  rfl

theorem test (ready : Ready r b i n) (within : i ≤ n) (small : n ≤ 64) :
    branch expected r = some (if i < n then 6809 else 6872) :=
  FillReader.exits ready within small

theorem advance_eq (m : Heap) (r : Reg) : advance expected m r = FillReader.bump m r := by
  simp only [advance,expected,FillPosting.saves.2,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem next (ready : Ready r b i n) (small : i < 64) (m : Heap) :
    ∃ t, advance expected m r = some t ∧ Ready t b (i+1) n := by
  rw [advance_eq]
  exact FillReader.next ready small m

theorem readback (m : Heap) (r : Reg) :
    (load expected m r).map Prod.snd = FillReader.loaded m r := by
  simp only [load,expected,FillReader.loaded,Option.bind_eq_bind]
  cases (FillReader.loadWords.mapM decode).bind (run m r) with
  | none => rfl
  | some t =>
    simp only [Option.bind_some]
    cases parse t.regs <;> rfl

def stable : FillReader.Op → Bool
  | .addi k .. | .add k .. | .mul k .. | .load k .. => decide (k < 3 ∨ 6 < k)
  | _ => false

theorem unchanged {ops : List FillReader.Op} {s t : FillReader.State}
    (safe : ops.all stable = true) (ok : ops.foldlM (FillReader.step m) s = some t)
    (k : Nat) (lo : 3 ≤ k) (hi : k ≤ 6) : t.regs k = s.regs k := by
  induction ops generalizing s with
  | nil =>
    simp [List.foldlM] at ok
    subst t
    rfl
  | cons op ops ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨first,tail⟩ := safe
    rw [List.foldlM_cons] at ok
    obtain ⟨u,step,done⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih tail done]
    cases op <;> simp only [stable,decide_eq_true_eq,Bool.false_eq_true] at first
    all_goals first | exact False.elim first | skip
    all_goals
      simp only [FillReader.step] at step
      try split at step
      all_goals cases step <;> simp only [FillReader.put] <;> split <;> first | omega | rfl

theorem preserved {t : Reg} {xs : List Nat} {w : Write}
    (ok : Ready r b i n) (loaded : load expected m r = some (t,xs,w)) :
    Ready t b i n ∧ t 7 = .integer w.key ∧ t 8 = .quantity w.base ∧
      t 23 = .quantity w.quoteReserve ∧ t 24 = .quantity w.fee := by
  simp only [load,expected,FillReader.decoded.2.2.1,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def] at loaded
  obtain ⟨v,ran,ok'⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨w',parsed,pack⟩ := Option.bind_eq_some_iff.mp ok'
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pack) |>.imp_right Prod.mk.inj
  have same := unchanged (s := ⟨r,[]⟩) (ops := FillReader.readCode)
    (by decide +kernel) ran
  refine ⟨⟨(same 3 (by decide) (by decide)).trans ok.index,
    (same 4 (by decide) (by decide)).trans ok.one,
    (same 5 (by decide) (by decide)).trans ok.length,
    (same 6 (by decide) (by decide)).trans ok.ptr⟩,?_⟩
  unfold parse at parsed
  repeat' first | split at parsed | (cases parsed <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩)

theorem fetch (region : Allocated b) (ready : Ready r b i n) (small : i < 64)
    {w : Write} (row : fields b m i = some w) :
    ∃ t, load expected m r = some (t,reads b i,w) ∧ Ready t b i n := by
  have seen := readback m r
  rw [FillReader.fetch region ready.ptr ready.index small,row,Option.map_some] at seen
  obtain ⟨⟨t,pair⟩,ok,eq⟩ := Option.map_eq_some_iff.mp seen
  change pair = _ at eq
  subst pair
  exact ⟨t,ok,(preserved ready ok).1⟩

end SoraSwap.CodeFillRead

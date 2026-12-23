/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputStages

/-! Only the packet positions consulted by this replay can affect its
result once transport admission is fixed. Include an attempted lookup
that fails, but stop at the first failure. All other positions may differ
in content, validity, length or presence. -/
namespace SoraSwap.CodeC10InputReads
open CodeC10Image (File)
open CodeC10InputTransport (Packet retain)
open CodeC10InputSelector (index nominal clear)
open CodeC10InputRecord (kind)
open CodeC10InputHost (cost)
open CodeC10InputSteps (State Op Command)
open CodeC10InputReplay (Capture initial eligible)
open CodeC10InputStages (fetch issue plan advance run execute prepare)

def requested (s : State) (gas : Nat) : Op → List Nat
  | .input .. =>
    if clear s.stage.vm && decide (cost ≤ gas) then
      if (kind (nominal s.stage.vm)).isSome then [index s.stage.vm] else []
    else []
  | _ => []

def attempted (s : State) (c : Command) :=
  if c.charge > s.gas then [] else requested s (s.gas-c.charge) c.op

def consulted (f : File) (rs : Packet) : State → List Command → List Nat
  | _,[] => []
  | s,c::cs => attempted s c ++
      match advance f rs s c with
      | none => []
      | some (_,t) => consulted f rs t cs

def viewed (a : Capture) :=
  if eligible a then consulted a.file a.raw (initial a) a.path else []

structure Unchanged (a b : Capture) : Prop where
  file : a.file = b.file
  snapshot : a.snapshot = b.snapshot
  admission : retain a.raw = retain b.raw
  cursor : a.cursor = b.cursor
  gas : a.gas = b.gas
  path : a.path = b.path
  packet : ∀ i ∈ viewed a, a.raw[i]? = b.raw[i]?

variable {rs ts : Packet} {f : File} {s : State} {gas : Nat} {op : Op}
    {c : Command} {cs : List Command} {a b : Capture}

theorem planned (h : ∀ i ∈ requested s gas op, rs[i]? = ts[i]?) :
    plan rs s gas op = plan ts s gas op := by
  cases op with
  | data | publish => rfl
  | input w k =>
    simp only [plan,issue]
    split
    · rename_i charged
      cases tag : kind (nominal s.stage.vm) with
      | none => simp only [fetch,NumericPrivate.select,tag,bind,Option.bind_none]
      | some ty =>
        have same := h (index s.stage.vm) (by simp [requested,charged,tag])
        simp only [fetch,NumericPrivate.select,same]
    · rfl

theorem advanced (h : ∀ i ∈ attempted s c, rs[i]? = ts[i]?) :
    advance f rs s c = advance f ts s c := by
  unfold advance
  split
  · rfl
  · rename_i enough
    rw [attempted,ite_eq_right enough] at h
    simp only [planned h]

theorem replayed (h : ∀ i ∈ consulted f rs s cs, rs[i]? = ts[i]?) :
    consulted f rs s cs = consulted f ts s cs ∧ run f rs s cs = run f ts s cs := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [consulted] at h
    have step := advanced (f := f) (s := s) (c := c) (rs := rs) (ts := ts)
      (fun i mem => h i (List.mem_append_left _ mem))
    simp only [consulted,run,← step]
    cases go : advance f rs s c with
    | none => exact ⟨rfl,rfl⟩
    | some p =>
      rcases p with ⟨e,t⟩
      rw [go] at h
      have tail := ih (s := t) (fun i mem => h i (List.mem_append_right _ mem))
      simp only [bind,Option.bind_some,tail.1,tail.2,and_self]

theorem captures (h : Unchanged a b) :
    viewed a = viewed b ∧ execute a = execute b := by
  have ok : eligible a = eligible b := by
    simp only [eligible,h.snapshot,h.admission,h.cursor,h.gas]
  have seed : initial a = initial b := by simp only [initial,h.snapshot,h.cursor,h.gas]
  simp only [viewed,execute,← ok]
  split
  · rename_i good
    have packet := h.packet
    rw [viewed,ite_eq_left good] at packet
    obtain ⟨seen,result⟩ := replayed packet
    rw [seen,result,h.file,seed,h.path]
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem sameView (h : Unchanged a b) : viewed a = viewed b :=
  (captures h).1

theorem executed (h : Unchanged a b) : execute a = execute b :=
  (captures h).2

theorem prepared (h : Unchanged a b) :
    prepare (.privateRun a) = prepare (.privateRun b) := by
  simp only [prepare,executed h,h.snapshot]

end SoraSwap.CodeC10InputReads

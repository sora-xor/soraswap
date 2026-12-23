/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputReads

/-! Erase every unconsulted private record while retaining the indices
of the others. A failed admission becomes a fixed rejected packet with
no payload. The replacement is a Lean replay witness. -/
namespace SoraSwap.CodeC10InputErase
open CodeC10InputTransport (Packet retain retained)
open CodeC10InputReplay (Capture Source eligible)
open CodeC10InputReads (Unchanged viewed)
open CodeC10InputStages (execute prepare request branches build)
open CodeC10InputTree (Job Call Batch)

open CodeC10InputSteps (Command State)
open CodeC10InputReads (consulted attempted)
open CodeC10InputStages (advance)
open CodeC10Image (File)

def quiet (cs : List Command) : Bool :=
  cs.all fun c => match c.op with
    | .input .. => false
    | _ => true

theorem silent {cs : List Command} (h : quiet cs) (f : File) (rs : Packet) (s : State) :
    consulted f rs s cs = [] := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [quiet,List.all_cons,Bool.and_eq_true] at h
    have rest : quiet cs := h.2
    have skip : attempted s c = [] := by
      have head := h.1
      unfold attempted
      split
      · rfl
      · cases eq : c.op <;> simp [eq,CodeC10InputReads.requested] at head ⊢
    rw [consulted,skip,List.nil_append]
    cases advance f rs s c with
    | none => rfl
    | some e => exact ih rest _

def mask (keep : List Nat) (rs : Packet) : Packet :=
  rs.mapIdx fun i raw => if i ∈ keep then raw else []

def blank : Packet := List.replicate 65 []

def erase (a : Capture) : Capture :=
  { a with raw := if retain a.raw then mask (viewed a) a.raw else blank }

variable {a : Capture} {rs : Packet} {i : Nat}

theorem admitted (ok : retain rs) (keep : List Nat) : retain (mask keep rs) := by
  obtain ⟨len,bounded⟩ := retained.mp ok
  apply retained.mpr
  refine ⟨by simpa only [mask,List.length_mapIdx] using len,?_⟩
  intro r hit
  obtain ⟨i,atI,rfl⟩ := List.mem_mapIdx.mp hit
  split
  · exact bounded _ (List.getElem_mem atI)
  · decide

theorem rejected : retain blank = false := by decide

theorem admission (a : Capture) : retain (erase a).raw = retain a.raw := by
  simp only [erase]
  split
  · rename_i ok
    exact (admitted ok _).trans ok.symm
  · rename_i fail
    exact rejected.trans (Bool.eq_false_iff.mpr fail).symm

theorem shape (ok : retain a.raw) :
    (erase a).raw.length = a.raw.length ∧
    ∀ i, (erase a).raw[i]? = a.raw[i]?.map (fun r => if i ∈ viewed a then r else []) := by
  simp only [erase,ok,ite_true,mask,List.length_mapIdx,List.getElem?_mapIdx]
  exact ⟨trivial,fun _ => trivial⟩

theorem empty (h : i ∉ viewed a) :
    ((erase a).raw[i]?).getD [] = [] := by
  by_cases ok : retain a.raw
  · rw [(shape ok).2]
    cases a.raw[i]? <;> simp [h]
  · simp only [erase,ite_eq_right ok]
    cases hit : blank[i]? with
    | none => rfl
    | some r =>
      exact (List.mem_replicate.mp (List.mem_of_getElem? hit)).2

theorem agrees (a : Capture) : Unchanged a (erase a) := by
  refine ⟨rfl,rfl,(admission a).symm,rfl,rfl,rfl,?_⟩
  intro i mem
  by_cases ok : retain a.raw
  · rw [(shape ok).2]
    cases a.raw[i]? <;> simp [mem]
  · simp [viewed,eligible,ok] at mem

theorem identical (a : Capture) :
    viewed (erase a) = viewed a ∧ execute (erase a) = execute a :=
  ⟨(CodeC10InputReads.sameView (agrees a)).symm,(CodeC10InputReads.executed (agrees a)).symm⟩

theorem twice (a : Capture) : erase (erase a) = erase a := by
  have eq : (erase (erase a)).raw = (erase a).raw := by
    by_cases h : retain a.raw
    · have ok : retain (erase a).raw := (admission a).trans h
      apply List.ext_getElem?
      intro i
      rw [(shape ok).2,(shape h).2,(identical a).1]
      cases a.raw[i]? <;> by_cases hit : i ∈ viewed a <;> simp [hit]
    · have fail : ¬retain (erase a).raw := by rw [admission]; exact h
      simp only [erase] at fail ⊢
      simp only [ite_eq_right h] at fail ⊢
      exact ite_eq_right fail
  exact congrArg (fun raw => {a with raw := raw}) eq

def scrub : Source → Source
  | .ordinary vm => .ordinary vm
  | .privateRun c => .privateRun (erase c)

def job (j : Job) := {j with source := scrub j.source}

def forest : List Call → List Call
  | [] => []
  | .child name j xs::ys => .child name (job j) (forest xs)::forest ys

def clean (x : Batch) : Batch := ⟨job x.root,forest x.calls⟩

inductive Agree : Source → Source → Prop where
  | ordinary (vm : CodeC10ScrubState.Image) : Agree (.ordinary vm) (.ordinary vm)
  | privateRun {a b : Capture} : Unchanged a b → Agree (.privateRun a) (.privateRun b)

def Jobs (j k : Job) :=
  Agree j.source k.source ∧ j.program = k.program ∧ j.finish = k.finish

inductive Calls : List Call → List Call → Prop where
  | nil : Calls [] []
  | cons {name j k xs ys us vs} :
      Jobs j k → Calls xs ys → Calls us vs →
      Calls (.child name j xs::us) (.child name k ys::vs)

def Match (x y : Batch) := Jobs x.root y.root ∧ Calls x.calls y.calls

theorem jobs {j k : Job} (h : Jobs j k) : request j = request k := by
  have same : prepare j.source = prepare k.source := by
    have src := h.1
    generalize j.source = x, k.source = y at src ⊢
    cases src with
    | ordinary => rfl
    | privateRun eq => exact CodeC10InputReads.prepared eq
  simp only [request,same,h.2.1,h.2.2]

theorem calls {xs ys : List Call} (h : Calls xs ys) : branches xs = branches ys := by
  induction h with
  | nil => rfl
  | cons h _ _ inner tail => simp only [branches,jobs h,inner,tail]

theorem same {x y : Batch} (h : Match x y) : build x = build y := by
  simp only [build,jobs h.1,calls h.2]

theorem covered (x : Batch) : Match x (clean x) := by
  have one (j : Job) : Jobs j (job j) := by
    refine ⟨?_,rfl,rfl⟩
    change Agree j.source (scrub j.source)
    cases j.source with
    | ordinary => exact .ordinary _
    | privateRun a => exact .privateRun (agrees a)
  refine ⟨one _,?_⟩
  change Calls x.calls (forest x.calls)
  induction x.calls using forest.induct with
  | case1 => rw [forest]; exact .nil
  | case2 _ _ _ _ sub tail => rw [forest]; exact .cons (one _) sub tail

theorem unchanged (x : Batch) : build (clean x) = build x :=
  (same (covered x)).symm

end SoraSwap.CodeC10InputErase

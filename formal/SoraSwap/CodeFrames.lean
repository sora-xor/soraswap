/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSpill

/-!
Track one cell per private call, including recursion. A load must read
the latest modeled store of that activation. The caller's register is
read from the machine before JAL. No equation about RET is assumed.
-/
namespace SoraSwap.CodeFrames
open CodeFlow (Text State instruction fetch edges)
open CodeAlias (Group Machine bank saved Restored)
open CodeSpill (Plan Frame action holds parked region loadWord)
open CodePassage (History)

abbrev Plans := Nat → Plan

def Chosen {α : Type} (g : Group) (f : Frame α) :=
  (f.tag.site,f.tag.target) ∈ g.calls

structure Checked (t : Text) (g : Group) (ps : Plans) : Prop where
  rows : ∀ i d, (i,d) ∈ g.calls → (ps d).entry = d ∧ CodeSpill.Checked t (ps d) g.alias
  jump : ∀ i d, (i,d) ∈ g.calls → instruction t i = .call d ∧
    CodeAlias.writes (fetch t i) g.alias = false

variable {α : Type} {g : Group} {t : Text} {ps : Plans} {m : Machine α}
  {xs : List Nat} {i j d root : Nat} {s : State}

def advance (ps : Plans) (r i w : Nat) (a : α) : List (Frame α) → List (Frame α)
  | [] => []
  | f :: rest => action (ps f.tag.target) r i w a f :: rest

def frames (t : Text) (g : Group) (ps : Plans) (m : Machine α) :
    List Nat → List (Frame α)
  | [] => []
  | i :: prior =>
    let fs := frames t g ps m prior
    let a := bank t m prior g.alias
    match instruction t i with
    | .call d => ⟨⟨i,d,a⟩,none⟩ :: fs
    | .ret => fs.tail
    | _ => advance ps g.alias i (fetch t i) a fs

theorem projection (ys : List Nat) :
    (frames t g ps m ys).map Frame.tag = saved t g m ys := by
  induction ys with
  | nil => rfl
  | cons k prior ih =>
    rw [frames,saved,← ih]
    cases instruction t k <;> cases frames t g ps m prior <;>
      simp only [advance,List.map_cons,List.map_nil,List.tail_cons,List.tail_nil,CodeSpill.tag]

/-- At the designated LD64, the destination must equal the contents of
    this activation's cell. Other loads and host results remain arbitrary. -/
def Reads (t : Text) (g : Group) (ps : Plans) (m : Machine α) : List Nat → Prop
  | [] => True
  | i :: prior => Reads t g ps m prior ∧
    ∀ f rest, frames t g ps m prior = f :: rest → Chosen g f →
      let p := ps f.tag.target
      i = p.load → fetch t i = loadWord p g.alias →
      ∀ v, f.cell = some v → bank t m (i :: prior) g.alias = v

/-- A suspended frame has no claim on current register contents. -/
def sound (g : Group) (ps : Plans) (i : Nat) (a : Option α) : List (Frame α) → Prop
  | [] => True
  | f :: rest => (Chosen g f → holds (ps f.tag.target) i a f) ∧
    sound g ps (f.tag.site + 1) none rest

theorem resume {a : α} {fs : List (Frame α)} (ok : sound g ps i none fs) :
    sound g ps i (some a) fs := by
  cases fs with
  | nil => trivial
  | cons f rest =>
    refine ⟨fun h => ?_,ok.2⟩
    obtain ⟨atPC,value⟩ := ok.1 h
    exact ⟨atPC,by split at value <;> simp_all⟩

theorem suspend {a : α} {fs : List (Frame α)} (ok : Checked t g ps)
    (prior : sound g ps i (some a) fs) (call : instruction t i = .call d) :
    sound g ps (i+1) none fs := by
  cases fs with
  | nil => trivial
  | cons f rest =>
    refine ⟨fun h => ?_,prior.2⟩
    obtain ⟨atPC,value⟩ := prior.1 h
    have inside := (ok.rows _ _ h).2.rows i atPC
    simp only [CodeSpill.row,call,Bool.and_eq_true] at inside
    rw [ite_eq_left inside.1.1.2] at value
    exact ⟨inside.1.2,by rw [ite_eq_left inside.2]; exact value⟩

theorem localStep (ok : Checked t g ps)
    (prior : sound g ps i (some (bank t m xs g.alias)) (frames t g ps m xs))
    (read : Reads t g ps m (i::xs))
    (noCall : ∀ d, instruction t i ≠ .call d) (hit : j ∈ edges i (instruction t i)) :
    sound g ps j (some (bank t m (i::xs) g.alias)) (frames t g ps m (i::xs)) := by
  have noRet : instruction t i ≠ .ret := by intro eq; simp [eq,edges] at hit
  have eq : frames t g ps m (i::xs) =
      advance ps g.alias i (fetch t i) (bank t m xs g.alias) (frames t g ps m xs) := by
    rw [frames]
    cases h : instruction t i <;> first | rfl | exact False.elim (noRet h) | exact False.elim (noCall _ h)
  rw [eq]
  cases back : frames t g ps m xs with
  | nil => trivial
  | cons f rest =>
    rw [back] at prior
    rw [advance,sound,CodeSpill.tag]
    refine ⟨fun chosen => ?_,prior.2⟩
    have track : Chosen g f := by simpa only [Chosen,CodeSpill.tag] using chosen
    have old := prior.1 track
    exact CodeSpill.follows old (CodeSpill.ordinary (ok.rows _ _ track).2 old.1 noCall hit)
      (fun same => by simp [bank,CodeAlias.update,same]) (read.2 f rest back track)

theorem history (ok : Checked t g ps) (h : History t root s xs) (read : Reads t g ps m xs) :
    Restored t g m xs ∧
    (frames t g ps m xs).map (fun f => f.tag.site+1) = s.stack ∧
    sound g ps s.pc (some (bank t m xs g.alias)) (frames t g ps m xs) := by
  induction h with
  | initial => exact ⟨trivial,rfl,trivial⟩
  | @more a b prior _ step ih =>
    obtain ⟨returns,stack,valid⟩ := ih read.1
    refine ⟨⟨returns,?_⟩,?_⟩
    · intro ret f rest found mem
      rw [← projection (ps := ps)] at found
      cases back : frames t g ps m prior with
      | nil => simp [back] at found
      | cons head tail =>
        rw [back,List.map_cons,List.cons.injEq] at found
        obtain ⟨rfl,_⟩ := found
        rw [back] at valid
        obtain ⟨inside,value⟩ := valid.1 mem
        have endPC := (ok.rows _ _ mem).2.rows a.pc inside
        simp only [CodeSpill.row,ret,Bool.not_eq_true'] at endPC
        simpa only [endPC,Bool.false_eq_true,↓reduceIte,Option.some.injEq] using value
    · cases step with
      | @ordinary i j stk noCall hit =>
        refine ⟨?_,localStep ok valid read noCall hit⟩
        have noRet : instruction t i ≠ .ret := by intro eq; simp [eq,edges] at hit
        change (frames t g ps m (i::prior)).map _ = stk
        change (frames t g ps m prior).map _ = stk at stack
        rw [frames]
        have next : (advance ps g.alias i (fetch t i) (bank t m prior g.alias)
            (frames t g ps m prior)).map (fun f => f.tag.site+1) = stk := by
          rw [← stack]
          cases frames t g ps m prior <;> simp [advance,CodeSpill.tag]
        cases h : instruction t i <;> first | exact False.elim (noRet h) | exact False.elim (noCall _ h) | exact next
      | @enter i dest stk call =>
        change sound g ps i _ _ at valid
        have eq : frames t g ps m (i::prior) =
            ⟨⟨i,dest,bank t m prior g.alias⟩,none⟩ :: frames t g ps m prior := by rw [frames,call]
        change (frames t g ps m (i::prior)).map _ = (i+1)::stk ∧ sound g ps dest _ (frames t g ps m (i::prior))
        rw [eq]
        refine ⟨by rw [List.map_cons,stack],fun tracked => ?_,suspend ok valid call⟩
        have mem : (i,dest) ∈ g.calls := tracked
        obtain ⟨entry,verified⟩ := ok.rows i dest mem
        have live := verified.live
        have start := verified.start
        rw [entry] at live start
        exact ⟨start,by simp [live,bank,CodeAlias.update,(ok.jump i dest mem).2]⟩
      | @leave i j stk ret =>
        change (frames t g ps m prior).map _ = j::stk at stack
        change (frames t g ps m (i::prior)).map _ = stk ∧ sound g ps j _ (frames t g ps m (i::prior))
        rw [frames,ret]
        cases back : frames t g ps m prior with
        | nil => simp [back] at stack
        | cons f fs =>
          rw [back,List.map_cons,List.cons.injEq] at stack
          rw [back] at valid
          obtain ⟨rfl,stack⟩ := stack
          exact ⟨stack,resume valid.2⟩

end SoraSwap.CodeFrames

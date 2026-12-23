/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TargetRows

/-!
Cover every C10 nested call, including words unreachable from public roots.
A path to a call must pass its exact binding load and the four intervening
instructions. Positive source-import labels also carry a static witness.
These are control-flow paths with both sides of each branch available.
-/
namespace SoraSwap.CodeC10Targets
open CodeC10Image (File Root text header layout)
open CodeFlow (Text State fetch)
open CodeC10TargetRows (Group Call Row op Bound register accepted names)
open CodeC10TargetFlow (History Reach Sequential)
open AssetAccess (Entry)

def emptyScan (t : Text) : Nat → Nat → Bool
  | 0, i => i >= t.size || fetch t i != 0x600000a9
  | d+1, i => emptyScan t d i && emptyScan t d (i + (1 <<< d))

def quiet (t : Text) (depth : Nat) := t.size ≤ (1 <<< depth) && emptyScan t depth 0

theorem clear {t : Text} {depth pos pc : Nat} (h : emptyScan t depth pos)
    (lo : pos ≤ pc) (hi : pc < pos + (1 <<< depth)) (live : pc < t.size) :
    fetch t pc ≠ 0x600000a9 := by
  induction depth generalizing pos with
  | zero =>
    have eq : pos = pc := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    simpa [emptyScan,Nat.not_le.mpr live] using h
  | succ d ih =>
    rw [emptyScan,Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : pc < pos + (1 <<< d)
    · exact ih h.1 lo side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem host {f : File} {pc : Nat} (call : op f pc = some (.syscall 0xa9)) :
    CodeC10Control.instruction (text f) pc = .host 0xa9 := by
  rw [CodeC10Control.instruction,CodeImage.fetch_eq]
  exact CodeC10Control.syscalls.mpr call

structure Result (files : List File) (bundle : List Entry) (f : File) (rs : List Root)
    (calls : List Call) : Prop where
  unique : (calls.map (fun c => c.site.pc)).Nodup
  complete : ∀ pc, pc < (text f).size → op f pc = some (.syscall 0xa9) →
    ∃ c ∈ calls, c.site.pc = pc
  exact : ∀ c ∈ calls, ∃ child ∈ files, layout child = true ∧
    Bound f child (CodeDigest.hash child) c ∧
    ∀ initial, register f c.site.pc initial = some c.index
  entries : calls ≠ [] →
    rs.map (fun r => (r.method,r.address)) = CodeC10Header.entries (header f)
  executed : ∀ r ∈ rs, r.address / 4 < (text f).size → ∀ s : State, ∀ xs,
    History (text f) (r.address / 4) s xs → s.pc < (text f).size →
    op f s.pc = some (.syscall 0xa9) →
      Sequential (text f) (r.address / 4) s.pc 5 xs ∧
      ∃ e ∈ bundle, e.name = f.owner ++ "." ++ r.method ∧
      ∃ c ∈ calls, c.site.pc = s.pc ∧ c.site.name ∈ names e
  imports : calls ≠ [] → ∀ r ∈ rs,
    ∃ e ∈ bundle, e.name = f.owner ++ "." ++ r.method ∧
      ∀ name ∈ names e, ∃ c ∈ calls,
        c.site.name = name ∧ Reach (text f) (r.address / 4) c.site.pc

variable {files : List File} {bundle : List Entry} {f child : File} {rs : List Root}
  {g : Group} {depth digest : Nat} {rows : List Row}

theorem leaf (h : quiet (text f) depth) : Result files bundle f rs [] := by
  simp only [quiet,Bool.and_eq_true,decide_eq_true_eq] at h
  have never (pc : Nat) (live : pc < (text f).size) (call : op f pc = some (.syscall 0xa9)) :
      False :=
    clear h.2 (Nat.zero_le pc) (by omega) live (CodeC10Control.rawService (host call)).1
  refine ⟨by simp,fun pc live call => False.elim (never pc live call),by simp,by simp,?_,by simp⟩
  exact fun _ _ _ s _ _ live call => False.elim (never s.pc live call)

theorem parent (member : child ∈ files) (valid : layout child)
    (hash : CodeDigest.hash child = digest)
    (roots : rs.map (fun r => (r.method,r.address)) = CodeC10Header.entries (header f))
    (flow : CodeC10TargetFlow.check (text f) g.marks depth)
    (links : accepted f child digest g)
    (paths : CodeC10TargetRows.check f g bundle rs rows) :
    Result files bundle f rs g.calls := by
  have every := CodeC10TargetFlow.checked flow
  simp only [accepted,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at links
  refine ⟨links.1,?_,?_,fun _ => roots,?_,?_⟩
  · intro pc live call
    have site := every pc live
    simp only [CodeC10TargetFlow.checkAt,host call,Bool.and_eq_true,List.any_eq_true,
      beq_iff_eq] at site
    obtain ⟨s,mem,eq,_⟩ := site.1
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨c,hit,eq⟩
  · intro c hit
    have dest := (links.2 c hit).2
    exact ⟨child,member,valid,hash.symm ▸ dest,CodeC10TargetRows.selected dest.1⟩
  · intro r mem live s xs trace _ call
    obtain ⟨e,inBundle,ok⟩ := CodeC10TargetRows.checked paths mem
    have safe := CodeC10TargetFlow.bounded every live
    have reach := (CodeC10TargetFlow.stack (CodeC10TargetFlow.run trace)).1
    obtain ⟨site,hit,eq,mark⟩ := CodeC10TargetFlow.located every safe reach (host call)
    obtain ⟨c,inCalls,rfl⟩ := List.mem_map.mp hit
    have straight := (CodeC10TargetFlow.straight every safe ok.start trace).1
    have distance := (links.2 c inCalls).1
    rw [eq] at distance
    rw [distance] at straight
    exact ⟨straight,e,inBundle,ok.named,c,inCalls,eq,(ok.agrees c inCalls mark).1⟩
  · intro _ r mem
    obtain ⟨e,inBundle,ok⟩ := CodeC10TargetRows.checked paths mem
    refine ⟨e,inBundle,ok.named,?_⟩
    intro name hit
    obtain ⟨c,inCalls,mark,eq⟩ := ok.total name hit
    exact ⟨c,inCalls,eq,(ok.agrees c inCalls mark).2⟩

def All (files : List File) (bundle : List Entry) :
    List (File × List Root) → List (List Call) → Prop
  | [],[] => True
  | (f,rs)::rest,cs::more => Result files bundle f rs cs ∧ All files bundle rest more
  | _,_ => False

end SoraSwap.CodeC10Targets

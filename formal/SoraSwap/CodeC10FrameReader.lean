/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameLedger
import SoraSwap.CodeC10LastWrite

/-! Rebuild frame reads from the active and immediately enclosing logs.
Only an ordinary external read may use the current heap. The root input
is a snapshot supplied to the invocation. Results use their own log. -/
namespace SoraSwap.CodeC10FrameReader
open CodeC10Region (Region Store Memory EqualOn memory inside contains ready)
open CodeC10FrameAccess (Frame floor child reading disjoint subset touches)
open CodeC10MemoryView (Slot Frames legal delivered add)
open CodeC10FrameLedger (Sound Local here localBytes)
open CodeC10MemoryPort (Space single fetch pop)
open CodeC10FrameReturn (finish restore)
open CodeC10LastWrite (lookup Latest Enclosed latest slice bytes word)
open CodeC10WordMemory (window load sameLoad)
open CodeC10ControlStep (Bank)

def cleanByte (fs : Frames) (i : Nat) :=
  i < floor && !(fs.any fun s => touches ⟨i,i+1⟩ s.desc)

def read (input : Memory) (u : Space) (i : Nat) : Option CodeC10Bitmap.Byte :=
  match u.frames with
  | [] => none
  | s::ss =>
    if inside s.desc.stack i || inside s.desc.results i then lookup s.writes i
    else if inside s.desc.args i then
      match ss with
      | [] => some (input i)
      | p::_ => lookup p.writes i
    else if cleanByte (s::ss) i then some (u.mem i) else none

def rebuilt (input : Memory) (u : Space) : Memory := fun i => (read input u i).getD 0

def view (input : Memory) (u : Space) : Space := {u with mem := rebuilt input u}

variable {top i a : Nat} {d f : Frame} {s p : Slot} {ss ps : Frames}
  {m old input : Memory} {w : Store} {b : Bank} {u v : Space} {r q : Region}

theorem active (ok : Sound top d input ⟨s::ss,m⟩) (zone : r = s.desc.stack ∨ r = s.desc.results)
    (initialized : ready r s.writes q) (hit : inside q i) :
    ∃ w, Latest s.writes i w ∧ contains r w.range ∧
      m i = w.byteAt (i - w.range.start) ∧
      read input ⟨s::ss,m⟩ i = some (m i) := by
  obtain ⟨_,_,_,start,own⟩ := here ok
  obtain ⟨w,last⟩ := latest initialized hit
  have bounded : Enclosed r s.writes := by
    intro a mem j live cell
    have loc := own.bounded a mem j live
    rcases zone with rfl|rfl
    · exact loc.1 cell
    · exact loc.2.1 cell
  have mem := subset (Bool.and_eq_true_iff.mp initialized).1 hit
  have sit : (inside s.desc.stack i || inside s.desc.results i) = true := by
    rw [Bool.or_eq_true]
    rcases zone with rfl|rfl
    · exact .inl mem
    · exact .inr mem
  have value := (localBytes own zone initialized start i hit).trans (last.contents start)
  refine ⟨w,last,last.contained bounded mem,value,?_⟩
  simp only [read,sit,ite_true,value,last.value]

theorem enclosing (ok : Sound top d input ⟨s::p::ps,m⟩) (hit : inside s.desc.args i) :
    ∃ w, Latest p.writes i w ∧ contains p.desc.stack w.range ∧
      m i = w.byteAt (i - w.range.start) ∧ lookup p.writes i = some (m i) := by
  cases ok with
  | nested before link _ own =>
    simp only [child,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at link
    rcases link.1.2 with empty|valid
    · simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hit
      omega
    obtain ⟨w,last,bound,value,_⟩ := active before (.inl rfl) valid hit
    have eq := (own.args i hit).trans value
    exact ⟨_,last,bound,eq,by rw [eq];exact last.value⟩

theorem argument (ok : Sound top d input ⟨s::ss,m⟩) (hit : inside s.desc.args i) :
    read input ⟨s::ss,m⟩ i = some (m i) := by
  have sep := (here ok).2.1
  have above : ¬inside s.desc.stack i := fun h => disjoint sep.1 h hit
  have out : ¬inside s.desc.results i := disjoint sep.2.2 hit
  simp only [read,Bool.eq_false_iff.mpr above,Bool.eq_false_iff.mpr out,
    Bool.or_self,Bool.false_eq_true,↓reduceIte,hit]
  cases ss with
  | nil =>
    cases ok with
    | base _ _ _ own => exact congrArg some (own.args i hit).symm
  | cons p ps =>
    obtain ⟨_,_,_,_,loaded⟩ := enclosing ok hit
    exact loaded

theorem heap (outside : CodeC10FrameAccess.external ((s::ss).map Slot.desc) q)
    (hit : inside q i) : read input ⟨s::ss,m⟩ i = some (m i) := by
  have each (v : Slot) (mem : v ∈ s::ss) :=
    CodeC10FrameAccess.outside outside hit (List.mem_map_of_mem (f := Slot.desc) mem)
  obtain ⟨lo,noStack,noArg,noRes⟩ := each s List.mem_cons_self
  have clear : cleanByte (s::ss) i := by
    simp only [cleanByte,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.any_eq_false]
    refine ⟨lo,fun v mem => ?_⟩
    obtain ⟨_,one,two,three⟩ := each v mem
    simp only [touches,CodeC10Region.overlaps,inside,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at *
    omega
  simp [read,noStack,noArg,noRes,clear]

theorem allowed (ok : Sound top d input ⟨s::ss,m⟩)
    (legalRead : legal s ss q true false) (hit : inside q i) :
    read input ⟨s::ss,m⟩ i = some (m i) := by
  rcases reading legalRead hit with ⟨_,init⟩|⟨arg,_⟩|ext
  · obtain ⟨_,_,_,_,value⟩ := active ok (.inl rfl) init hit
    exact value
  · exact argument ok (subset arg hit)
  · exact heap ext hit

theorem equal (ok : Sound top d input ⟨s::ss,m⟩) (legalRead : legal s ss q true false) :
    EqualOn q (rebuilt input ⟨s::ss,m⟩) m := by
  intro i hit
  simp only [rebuilt,allowed ok legalRead hit,Option.getD_some]

theorem views (ok : Sound top d input u) :
    single (view input u) = single u ∧ fetch (view input u) = fetch u := by
  rcases u with ⟨_|⟨s,ss⟩,m⟩
  · exact ⟨rfl,rfl⟩
  constructor
  · funext i
    simp only [single,view]
    split
    · rename_i valid
      exact congrArg some (equal ok valid.2 i (by simp [inside]))
    · rfl
  · funext a
    simp only [fetch,view]
    split
    · rename_i valid
      exact congrArg some (sameLoad (equal ok valid.2))
    · rfl

theorem finished (ok : Sound top d input ⟨s::ss,m⟩) (done : finish s.desc s.writes b) :
    EqualOn s.desc.results (rebuilt input ⟨s::ss,m⟩) m := by
  intro i hit
  obtain ⟨_,_,_,_,value⟩ := active ok (.inr rfl) (restore done).2.2.2 hit
  simp only [rebuilt,value,Option.getD_some]

theorem packet (ok : Sound top d input ⟨s::ss,m⟩) (done : finish s.desc s.writes b) :
    delivered s.desc.results (rebuilt input ⟨s::ss,m⟩) = delivered s.desc.results m := by
  unfold delivered
  congr 1
  funext j
  split
  · exact finished ok done _ (by assumption)
  · rfl

/-- Pop using only the child's completed log for the bytes added to its parent. -/
def leave (input : Memory) (u : Space) (b : Bank) : Option Space :=
  (pop (view input u) b).map fun out => {out with mem := u.mem}

theorem pop_eq (ok : Sound top d input u) (b : Bank) :
    leave input u b = pop u b := by
  rcases u with ⟨_|⟨s,_|⟨p,ps⟩⟩,m⟩
  · rfl
  · rfl
  simp only [leave,pop,view]
  split
  · rename_i done
    rw [packet ok done]
    rfl
  · rfl

end SoraSwap.CodeC10FrameReader

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameReader

/-! At an internal call, each argument word belongs to the caller's
stack log. At a successful return, the child's active result log and
the caller's delivered log reconstruct the same word. -/
namespace SoraSwap.CodeC10FrameWords
open CodeC10FrameAccess (Frame layout permit disjoint child subset)
open CodeC10FrameLedger (Sound here)
open CodeC10FrameReader (active enclosing)
open CodeC10FrameReturn (finish)
open CodeC10Region (Store Memory Region EqualOn contains inside ready memory table)
open CodeC10MemoryView (Slot Frames legal add delivered)
open CodeC10MemoryPort (Space fetch pop)
open CodeC10WordMemory (window valid load)
open CodeC10LastWrite (Latest slice)
open CodeC10ControlStep (Bank)

variable {top a i j n : Nat} {d : Frame} {s p : Slot} {ps ss : Frames}
  {input m : Memory} {b : Bank} {v : Space} {z : Region} {ws : List Store}

structure AtWord (z : Region) (ws : List Store) (m : Memory) (a : Nat) : Prop where
  valid : CodeC10WordMemory.valid a
  ready : CodeC10Region.ready z ws (window a)
  word : CodeC10LastWrite.word ws a = some (CodeC10WordMemory.load m a)
  bytes : slice ws (window a) = some (NoritoChecksum.little 8 (CodeC10WordMemory.load m a).toNat)
  origin : ∀ i, inside (window a) i → ∃ w, Latest ws i w ∧ contains z w.range ∧
    m i = w.byteAt (i - w.range.start)
  noStale : ∀ initial, EqualOn (window a) (memory initial ws) m
  load : ∀ initial, CodeC10WordMemory.load (memory initial ws) a = CodeC10WordMemory.load m a

theorem reconstructed (aligned : valid a) (within : contains z (window a))
    (known : ∀ i, inside (window a) i → ∃ w, Latest ws i w ∧ contains z w.range ∧
      m i = w.byteAt (i - w.range.start)) :
    AtWord z ws m a := by
  have initialized : ready z ws (window a) := by
    apply (CodeC10Region.complete within).mpr
    intro i hit
    obtain ⟨w,last,held,_⟩ := known i hit
    exact ⟨w,List.mem_of_find?_eq_some last.found,held,last.hit⟩
  have same (initial : Memory) : EqualOn (window a) (memory initial ws) m := by
    intro i hit
    obtain ⟨w,last,_,value⟩ := known i hit
    exact (last.contents initial).trans value.symm
  have eq : CodeC10LastWrite.word ws a = some (load m a) := by
    rw [CodeC10LastWrite.word_eq initialized m,CodeC10WordMemory.sameLoad (same m)]
  exact ⟨aligned,initialized,eq,CodeC10LastWrite.word_iff.mp eq,known,same,
    fun initial => CodeC10WordMemory.sameLoad (same initial)⟩

theorem tableWord (ok : table a n = some z) (live : j < n) :
    valid (z.start+j*8) ∧ contains z (window (z.start+j*8)) := by
  obtain ⟨base,extent,limit,align,_⟩ := CodeC10Region.extent ok
  simp [valid,contains,window,base,align]
  omega

theorem argumentAt (ok : Sound top d input ⟨s::p::ps,m⟩)
    (aligned : valid a) (within : contains s.desc.args (window a)) :
    AtWord p.desc.stack p.writes m a ∧ fetch ⟨s::p::ps,m⟩ a = some (load m a) := by
  have start : inside (window a) a := by simp [window,inside]
  have atArg := subset within start
  have no : ¬contains s.desc.stack (window a) := fun hit =>
    disjoint (here ok).2.1.1 (subset hit start) atArg
  have held : contains p.desc.stack (window a) := by
    cases ok with
    | nested prior link saved own =>
      simp only [child,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at link
      rcases link.1.2 with empty|ready
      · simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at atArg
        omega
      · have args := (Bool.and_eq_true_iff.mp ready).1
        simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at within args ⊢
        omega
  refine ⟨reconstructed aligned held ?_,?_⟩
  · intro i hit
    obtain ⟨w,last,area,val,_⟩ := enclosing ok (subset within hit)
    exact ⟨w,last,area,val⟩
  · simp [fetch,legal,permit,aligned,no,within]

theorem argument (ok : Sound top d input ⟨s::p::ps,m⟩)
    (live : j < (s.desc.args.stop - s.desc.args.start) / 8) :
    let a := s.desc.args.start + j*8
    AtWord p.desc.stack p.writes m a ∧ fetch ⟨s::p::ps,m⟩ a = some (load m a) := by
  have shape := (here ok).1
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at shape
  obtain ⟨aligned,held⟩ := tableWord shape.1.1.1.2 live
  exact argumentAt ok aligned held

theorem AtWord.byte (ok : AtWord z ws m a) (lt : j < 8) :
    ∃ w, Latest ws (a+j) w ∧ contains z w.range ∧
      m (a+j) = w.byteAt (a+j - w.range.start) ∧
      (NoritoChecksum.little 8 (CodeC10WordMemory.load m a).toNat)[j]? = some ⟨m (a+j)⟩ := by
  have hit : inside (window a) (a+j) := by simp [inside,window,lt]
  obtain ⟨w,last,area,val⟩ := ok.origin _ hit
  obtain ⟨u,first,cell⟩ := CodeC10LastWrite.atWord ok.word lt
  cases last.unique first
  exact ⟨w,last,area,val,by rw [val]; exact cell⟩

theorem resultAt (ok : Sound top d input ⟨s::ss,m⟩) (done : finish s.desc s.writes b)
    (aligned : valid a) (within : contains s.desc.results (window a)) :
    AtWord s.desc.results s.writes m a := by
  apply reconstructed aligned within
  intro i hit
  obtain ⟨w,last,area,val,_⟩ := active ok (.inr rfl) (CodeC10FrameReturn.restore done).2.2.2
    (subset within hit)
  exact ⟨w,last,area,val⟩

theorem result (ok : Sound top d input ⟨s::ss,m⟩) (done : finish s.desc s.writes b)
    (live : j < s.desc.words) :
    AtWord s.desc.results s.writes m (s.desc.results.start+j*8) := by
  obtain ⟨aligned,held⟩ := tableWord (CodeC10FrameAccess.resultShape (here ok).1).2.1 live
  exact resultAt ok done aligned held

theorem deliveredByte (hit : inside z i) (m : Memory) (ws : List Store) :
    Latest (delivered z m :: ws) i (delivered z m) ∧
    m i = (delivered z m).byteAt (i - z.start) := by
  constructor
  · apply CodeC10LastWrite.latest_iff.mpr
    simp [CodeC10LastWrite.writer,delivered,hit]
  · have lo : z.start ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
    simp [delivered,Nat.add_sub_of_le lo,hit]

structure Returned (s p : Slot) (ps : Frames) (m : Memory) (v : Space) (a : Nat) : Prop where
  resumed : v = ⟨add p (delivered s.desc.results m) :: ps,m⟩
  child : AtWord s.desc.results s.writes m a
  parent : AtWord p.desc.stack (delivered s.desc.results m :: p.writes) m a
  packet : ∀ i, inside (window a) i →
    Latest (delivered s.desc.results m :: p.writes) i (delivered s.desc.results m)
  withheld : fetch ⟨s::p::ps,m⟩ a = none
  fetch : CodeC10MemoryPort.fetch v a = some (load m a)

theorem returnedAt (ok : Sound top d input ⟨s::p::ps,m⟩)
    (step : pop ⟨s::p::ps,m⟩ b = some v) (aligned : valid a)
    (within : contains s.desc.results (window a)) :
    Returned s p ps m v a := by
  simp only [pop] at step
  split at step
  · rename_i done
    cases Option.some.inj step
    have contained : contains p.desc.stack s.desc.results := by
      cases ok with
      | nested _ link _ _ => exact (CodeC10FrameAccess.nested link).2.1
    have held : contains p.desc.stack (window a) := by
      simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at within contained ⊢
      omega
    have received : AtWord p.desc.stack (delivered s.desc.results m :: p.writes) m a := by
      apply reconstructed aligned held
      intro i hit
      obtain ⟨first,val⟩ := deliveredByte (subset within hit) m p.writes
      exact ⟨_,first,contained,val⟩
    refine ⟨rfl,resultAt ok done aligned within,received,
      fun _ hit => (deliveredByte (subset within hit) m p.writes).1,?_,?_⟩
    · simp only [fetch]
      split
      · rename_i allowed
        have hit : inside (window a) a := by simp [inside,window]
        exact (CodeC10FrameAccess.results allowed.2 hit (here ok).2.1 (subset within hit)).elim
      · rfl
    · simp [fetch,legal,permit,aligned,add,held,received.ready]
  · contradiction

theorem returned (ok : Sound top d input ⟨s::p::ps,m⟩)
    (step : pop ⟨s::p::ps,m⟩ b = some v) (live : j < s.desc.words) :
    Returned s p ps m v (s.desc.results.start+j*8) := by
  obtain ⟨aligned,held⟩ := tableWord (CodeC10FrameAccess.resultShape (here ok).1).2.1 live
  exact returnedAt ok step aligned held

/-- Even rebuilding the packet from another initial child memory and
placing it over an arbitrary older caller log gives the same word. -/
theorem Returned.independent (ok : Returned s p ps m v a)
    (entry prior : Memory) (older : List Store) :
    let packet := delivered s.desc.results (memory entry s.writes)
    EqualOn (window a) (memory prior (packet :: older)) m ∧
    CodeC10LastWrite.word (packet :: older) a = some (load m a) := by
  have within := (Bool.and_eq_true_iff.mp ok.child.ready).1
  have fresh : AtWord s.desc.results (delivered s.desc.results (memory entry s.writes) :: older) m a := by
    apply reconstructed ok.child.valid within
    intro i hit
    obtain ⟨first,val⟩ := deliveredByte (subset within hit) (memory entry s.writes) older
    exact ⟨_,first,by simp [delivered,contains],(ok.child.noStale entry _ hit).symm.trans val⟩
  exact ⟨fresh.noStale prior,fresh.word⟩

theorem registers (ok : Sound top d input ⟨s::p::ps,m⟩)
    (step : pop ⟨s::p::ps,m⟩ b = some v) (live : j < (b 11).toNat) :
    Returned s p ps m v ((b 10).toNat+j*8) := by
  have done : finish s.desc s.writes b := by
    simp only [pop] at step
    split at step
    · assumption
    · contradiction
  obtain ⟨_,base,count,_⟩ := CodeC10FrameReturn.restore done
  rw [base]
  rw [count] at live
  exact returned ok step live

end SoraSwap.CodeC10FrameWords

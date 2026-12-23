/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillHeap

/-!
Merging DLMM fill lists of different lengths at a common base.
Use the same guard for every shared live word. A word live on only
one arm can come from that arm regardless of the guard. The selected
length still governs consumption. See FILL_BRANCHES.md for assumptions.
-/
namespace SoraSwap.FillBranches

open FillHeap (Heap Represents Frame addr fields consume commit view)
open SwapExecution (Pool Write record writes keys posted)
open SwapArithmetic.Projection (offer plan)

variable {base i j : Nat} {h a d : Heap} {ws xs ys : List Write}

/-- Exclusive end of the live region. Includes both header words. -/
def stop (b count : Nat) := b + 16 + 32*count

/-- Read fixed word addresses. The two exclusive tails cannot overlap.
    Retain an unguarded payload there, even on the shorter branch.
    The common prefix, both headers and any surrounding memory use g. -/
def merge (b : Nat) (g : Bool) (na nd : Nat) (left right : Heap) : Heap :=
  fun x =>
    if stop b nd ≤ x ∧ x < stop b na then left x
    else if stop b na ≤ x ∧ x < stop b nd then right x
    else if g then left x else right x

/-- Includes the header and the capacity, even at length zero. -/
theorem selected (g : Bool) (na nd : Nat) (x : Nat)
    (live : x < stop base (if g then na else nd)) :
    merge base g na nd a d x = (if g then a else d) x := by
  cases g <;> simp only [merge,Bool.false_eq_true,ite_false,ite_true] at *
  · rw [ite_eq_right (by omega),ite_self]
  · rw [ite_eq_right (show ¬ (stop base na ≤ x ∧ x < stop base nd) by omega),ite_self]

theorem outside (g : Bool) (na nd : Nat) (small : na ≤ 64) (short : nd ≤ 64) :
    Frame base 64 (if g then a else d) (merge base g na nd a d) := by
  intro x far
  unfold merge stop
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  cases g <;> rfl

private theorem fits_word (below : i < j) {k : Nat} (field : k < 4) :
    stop base i ≤ addr base i k ∧ addr base i k < stop base j := by
  unfold addr stop
  omega

/-- The physical row is copied from the longer arm for *both* outcomes.
    It can contain a complete, convincing-looking stale payment. -/
theorem exclusive (g : Bool) {na nd : Nat} (live : i < na) (spare : nd ≤ i)
    (field : j < 4) :
    merge base g na nd a d (addr base i j) = a (addr base i j) := by
  have bound := fits_word (base := base) live field
  exact ite_eq_left ⟨by unfold stop at *; omega,bound.2⟩

private theorem agrees (ok : Represents base h ws) {t : Heap}
    (same : ∀ x, x < stop base ws.length → t x = h x) : Represents base t ws := by
  refine ⟨(same _ (by unfold stop; omega)).trans ok.count,
    (same _ (by unfold stop; omega)).trans ok.capacity,rfl,ok.live.2.1,?_⟩
  intro k
  rw [← ok.live.2.2 k]
  by_cases hit : k < ws.length
  · have eq (j : Nat) (field : j < 4) :
        t (addr base k j) = h (addr base k j) :=
      same _ (fits_word hit field).2
    simp only [FillBuffer.read,view,fields,eq 0 (by decide),eq 1 (by decide),
      eq 2 (by decide),eq 3 (by decide)]
    rfl
  · simp [FillBuffer.read,view,hit]

theorem joined (left : Represents base a xs) (right : Represents base d ys) (g : Bool) :
    Represents base (merge base g xs.length ys.length a d) (if g then xs else ys) := by
  have keep := selected (base := base) (a := a) (d := d) g xs.length ys.length
  cases g
  · exact agrees right keep
  · exact agrees left keep

/-- A live-row reader must test the selected header *before* decoding.
    The static capacity and field types alone cannot establish membership. -/
def slot (b : Nat) (m : Heap) (k : Nat) : Option Write := do
  let .raw count := m b | none
  guard (count ≤ 64 ∧ m (b+8) = .raw 64)
  FillBuffer.read (view b m count) k

theorem lookup (ok : Represents base h ws) (i : Nat) : slot base h i = ws[i]? := by
  have bound : ws.length ≤ 64 := ok.live.2.1
  simpa [slot,ok.count,ok.capacity,guard,bound] using ok.live.2.2 i

theorem masked (left : Represents base a xs) (right : Represents base d ys)
    (g : Bool) (i : Nat) :
    let t := merge base g xs.length ys.length a d
    slot base t i = (if g then xs[i]? else ys[i]?) ∧
      consume base t = some (if g then xs else ys) := by
  have ok := joined left right g
  exact ⟨by rw [lookup ok]; cases g <;> rfl, FillHeap.readback ok⟩

structure Visit where
  append : Bool
  candidate : Write

def emitted : List Visit → List Write
  | [] => []
  | v :: vs => if v.append then v.candidate :: emitted vs else emitted vs

theorem at_most (vs : List Visit) : (emitted vs).length ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [emitted,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · omega

/-- A skipped visit never overflows, even when the list is full. The
    candidate on a skipped arm is already a semantic value. No evaluation
    or memory access on an unselected VM path is justified by this model. -/
def step (b : Nat) (m : Heap) (v : Visit) : Option Heap := do
  let .raw n := m b | none
  if n < 64 then
    return merge b v.append (n+1) n (commit b m n v.candidate) m
  else if v.append then none else return m

def run (b : Nat) : Heap → List Visit → Option Heap
  | m, [] => some m
  | m, v :: vs => do run b (← step b m v) vs

/-- When the two arms differ by this one append, only the length needs
    an explicit conditional word. Keep all four candidate words, even
    if this valuation of the guard skips the visit. -/
theorem length_only (ok : Represents base h ws) (room : ws.length < 64)
    (g : Bool) (w : Write) :
    step base h ⟨g,w⟩ =
      some (FillHeap.store (FillHeap.row base h ws.length w)
        base (.raw (if g then ws.length+1 else ws.length))) := by
  simp only [step,ok.count,ite_eq_left room]
  apply congrArg some
  funext x
  by_cases header : x = base
  · subst x
    have low : base < stop base ws.length := by unfold stop; omega
    have high : base < stop base (ws.length+1) := by unfold stop; omega
    cases g <;> simp [merge,Nat.not_le.mpr low,Nat.not_le.mpr high,commit,FillHeap.store,ok.count]
  have reverse : ¬ (stop base (ws.length+1) ≤ x ∧ x < stop base ws.length) := by
    unfold stop; omega
  simp only [merge,ite_eq_right reverse,commit,FillHeap.store,ite_eq_right header]
  split
  · rfl
  · rename_i far
    have outsideRow : FillHeap.row base h ws.length w x = h x := by
      unfold stop at far
      simp only [FillHeap.row,FillHeap.store,addr]
      repeat' first | rfl | omega | split
    rw [outsideRow,ite_self]

theorem take (w : Write) :
    step base h ⟨true,w⟩ = FillHeap.push base h w := by
  have yes (n : Nat) (a : Heap) : merge base true (n+1) n a h = a := by
    funext x
    simp only [merge,ite_true,stop]
    rw [ite_eq_right (show ¬ (base+16+32*(n+1) ≤ x ∧ x < base+16+32*n) by omega),ite_self]
  unfold step FillHeap.push
  cases h base <;> simp [yes]

theorem full (ok : Represents base h ws) (count : ws.length = 64) (w : Write) :
    step base h ⟨true,w⟩ = none ∧ step base h ⟨false,w⟩ = some h := by
  exact ⟨(take _).trans (FillHeap.deny ok count w),by simp [step,ok.count,count]⟩

private theorem skip (ok : Represents base h ws) (w : Write) :
    ∃ t, step base h ⟨false,w⟩ = some t ∧ Represents base t ws ∧ Frame base 64 h t := by
  have count : ws.length ≤ 64 := ok.live.2.1
  by_cases room : ws.length < 64
  · obtain ⟨t,push,next,_⟩ := FillHeap.appended ok room w
    have stored : commit base h ws.length w = t := by
      simpa [FillHeap.push,ok.count,room] using push
    refine ⟨_,?_,joined next ok false,outside false _ _ next.live.2.1 count⟩
    simp [step,ok.count,room,stored]
  · exact ⟨h,(full ok (by omega) w).2,ok,fun _ _ => rfl⟩

variable {vs : List Visit} {t : Heap}

private theorem inside {n : Nat} (small : n ≤ 64) (keep : Frame base n h t) :
    Frame base 64 h t := fun x far => keep x (by omega)

private theorem chain (one : Frame base 64 h a) (two : Frame base 64 a d) :
    Frame base 64 h d := fun x far => (two x far).trans (one x far)

/-- Characterize failure and the whole postcondition together. No
    bound on the number of guards or on the unused memory is needed. -/
theorem outcome (ok : Represents base h ws) (vs : List Visit) :
    match run base h vs with
    | none => 64 < ws.length + (emitted vs).length
    | some t => Represents base t (ws ++ emitted vs) ∧ Frame base 64 h t := by
  induction vs generalizing ws h with
  | nil => exact ⟨by simpa [emitted], fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨g,w⟩ := v
    have count : ws.length ≤ 64 := ok.live.2.1
    cases g with
    | false =>
      obtain ⟨mid,answer,rep,keep⟩ := skip ok w
      have proceed : run base h (⟨false,w⟩ :: vs) = run base mid vs := by
        rw [run,answer]; rfl
      simp only [proceed,emitted,Bool.false_eq_true,ite_false]
      have later := ih rep
      cases done : run base mid vs with
      | none => rwa [done] at later
      | some t =>
        rw [done] at later
        exact ⟨later.1,chain keep later.2⟩
    | true =>
      by_cases room : ws.length < 64
      · obtain ⟨mid,answer,rep,keep⟩ := FillHeap.appended ok room w
        have proceed : run base h (⟨true,w⟩ :: vs) = run base mid vs := by
          rw [run,take,answer]; rfl
        simp only [proceed,emitted,ite_true]
        have later := ih rep
        cases done : run base mid vs with
        | none => simpa [done,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later
        | some t =>
          rw [done] at later
          exact ⟨by simpa using later.1,chain (inside room keep) later.2⟩
      · simp [run,(full ok (by omega) w).1,emitted]; omega

theorem denied (ok : Represents base h ws) :
    run base h vs = none ↔ 64 < ws.length + (emitted vs).length := by
  have info := outcome ok vs
  cases done : run base h vs with
  | none => rw [done] at info; exact iff_of_true rfl info
  | some t =>
    rw [done] at info
    have bound : (ws ++ emitted vs).length ≤ 64 := info.1.live.2.1
    simp at bound
    simp [Nat.not_lt_of_ge bound]

theorem decode (ok : Represents base h ws) (vs : List Visit) :
    (run base h vs).bind (consume base) =
      if ws.length + (emitted vs).length ≤ 64 then some (ws ++ emitted vs) else none := by
  have info := outcome ok vs
  cases done : run base h vs with
  | none =>
    have large := (denied ok).mp done
    rw [ite_eq_right (by omega)]
    rfl
  | some t =>
    rw [done] at info
    have bound : (ws ++ emitted vs).length ≤ 64 := info.1.live.2.1
    rw [ite_eq_left (by simpa using bound)]
    exact FillHeap.readback info.1

/-- Includes the empty prefix and every intermediate length. Indices
    after the last visit give the final state. -/
theorem prefix_bound (ok : Represents base h ws) (done : run base h (vs.take i) = some t) :
    ∃ n, t base = .raw n ∧ n = ws.length + (emitted (vs.take i)).length ∧
      ws.length ≤ n ∧ n ≤ min 64 (ws.length + i) ∧ Frame base 64 h t := by
  have info := outcome ok (vs.take i)
  rw [done] at info
  have bound : (ws ++ emitted (vs.take i)).length ≤ 64 := info.1.live.2.1
  rw [List.length_append] at bound
  have steps := Nat.le_trans (at_most (vs.take i)) (List.length_take_le i vs)
  refine ⟨_,info.1.count,List.length_append,?_,?_,info.2⟩ <;> rw [List.length_append] <;> omega

/-- Later visits may overwrite or skip the previously inactive rows.
    The selected live list still determines success and every field read. -/
theorem resume (left : Represents base a xs) (right : Represents base d ys)
    (g : Bool) (vs : List Visit) :
    (run base (merge base g xs.length ys.length a d) vs).bind (consume base) =
      if g then (run base a vs).bind (consume base)
      else (run base d vs).bind (consume base) := by
  rw [decode (joined left right g),decode left,decode right]
  cases g <;> rfl


theorem sequence (base : Nat) (h : Heap) (pre rest : List Visit) :
    run base h (pre ++ rest) = (run base h pre).bind (fun t => run base t rest) := by
  induction pre generalizing h with
  | nil => rfl
  | cons v pre ih =>
    rw [List.cons_append, run, run]
    cases step base h v with
    | none => rfl
    | some t => exact ih t

private theorem excess {n : Nat} (start : n ≤ 64)
    (large : 64 < n + (emitted vs).length) :
    ∃ pre w rest, vs = pre ++ ⟨true,w⟩ :: rest ∧ n + (emitted pre).length = 64 := by
  induction vs generalizing n with
  | nil => simp [emitted] at large; omega
  | cons v vs ih =>
    obtain ⟨g,w⟩ := v
    cases g with
    | false =>
      obtain ⟨pre,x,rest,eq,full⟩ := ih start (by simpa [emitted] using large)
      exact ⟨⟨false,w⟩ :: pre,x,rest,by simp [eq],by simpa [emitted] using full⟩
    | true =>
      by_cases full : n = 64
      · exact ⟨[],w,vs,rfl,by simpa [emitted]⟩
      simp [emitted] at large
      obtain ⟨pre,x,rest,eq,bound⟩ := ih (n := n+1) (by omega) (by omega)
      exact ⟨⟨true,w⟩ :: pre,x,rest,by simp [eq],by simp [emitted]; omega⟩

/-- An unsuccessful history contains an actual denied append following a
    successful prefix. Overflow cannot be reported for a skipped visit. -/
theorem first_denied (ok : Represents base h ws) :
    run base h vs = none ↔
    ∃ pre w rest t, vs = pre ++ ⟨true,w⟩ :: rest ∧
      run base h pre = some t ∧ t base = .raw 64 ∧ step base t ⟨true,w⟩ = none := by
  constructor
  · intro failed
    obtain ⟨pre,w,rest,eq,count⟩ := excess (n := ws.length) ok.live.2.1 ((denied ok).mp failed)
    have result := outcome ok pre
    cases done : run base h pre with
    | none => have large := (denied ok).mp done; omega
    | some t =>
      rw [done] at result
      have n : (ws ++ emitted pre).length = 64 := by simpa using count
      exact ⟨pre,w,rest,t,eq,done,by rw [result.1.count,n],(full result.1 n w).1⟩
  · rintro ⟨pre,w,rest,t,rfl,done,_,failed⟩
    simp [sequence,done,run,failed]

/-! Link to the unmerged heap walker without assuming the final trade
    passes minimum output, full-fill or alignment checks. -/

def history (p : Pool) : List Int → Nat → List Visit
  | [], _ => []
  | k :: ks, left =>
    let (used,paid) := offer p.cfg (p.read k) left
    let trade := decide (0 < used ∧ 0 < paid)
    ⟨trade, record p k used paid⟩ :: history p ks (if trade then left-used else left)

theorem visits (p : Pool) (ks : List Int) (amount : Nat) :
    (history p ks amount).length = ks.length ∧
    emitted (history p ks amount) = writes p ks amount := by
  induction ks generalizing amount with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    rw [history,writes]
    cases offer p.cfg (p.read k) amount with
    | mk used paid =>
      by_cases trade : 0 < used ∧ 0 < paid
      · simp [trade,emitted,ih]
      · simp [trade,emitted,ih]

private theorem publish (base : Nat) (h : Heap) (ws : List Write) :
    run base h (ws.map (Visit.mk true)) = FillHeap.publish base h ws := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,run,take,FillHeap.publish]
    cases FillHeap.push base h w with
    | none => rfl
    | some t => exact ih t

private theorem emits (ws : List Write) : emitted (ws.map (Visit.mk true)) = ws := by
  induction ws <;> simp_all [emitted]

theorem agrees_with_publish (ok : Represents base h ws) (vs : List Visit) :
    (run base h vs).bind (consume base) =
      (FillHeap.publish base h (emitted vs)).bind (consume base) := by
  rw [← publish,decode ok,decode ok,emits]

def inspect (base : Nat) (r : Nat × Nat × Heap) : Option (Nat × Nat × List Write) := do
  return (r.1,r.2.1,← consume base r.2.2)

theorem walk (ok : Represents base h ws) (p : Pool) (ks : List Int) (amount : Nat) :
    let totals := plan p.cfg (ks.map p.read) amount
    ((run base h (history p ks amount)).bind (consume base)).map
      (fun records => (totals.remaining,totals.output,records)) =
      (FillHeap.walk p base ks amount h).bind (inspect base) := by
  rw [agrees_with_publish ok,(visits p ks amount).2,FillHeap.factor]
  cases FillHeap.publish base h (writes p ks amount) with
  | none => rfl
  | some t => cases read : consume base t <;> simp [inspect,read]


/-- Each prefix of an actual scan fits before the swap's final acceptance
    check. The visit counter increases even on an empty bin. -/
theorem planned (base : Nat) (m : Heap) (p : Pool) (amount i : Nat) :
    let vs := history p (keys p amount) amount
    ∃ t n, run base (FillHeap.init base m) (vs.take i) = some t ∧
      t base = .raw n ∧ n ≤ min 64 i ∧
      consume base t = some (emitted (vs.take i)) ∧ Frame base 64 m t := by
  let vs := history p (keys p amount) amount
  have size : (emitted vs).length ≤ 64 := by
    obtain ⟨_,_,rep,_⟩ := FillHeap.materialized p amount base m
    rw [show emitted vs = posted p amount from (visits p _ amount).2]
    exact rep.live.2.1
  have init := FillHeap.empty base m
  have done : ∃ last, run base (FillHeap.init base m) vs = some last := by
    cases finished : run base (FillHeap.init base m) vs with
    | none => have large := (denied init).mp finished; simp at large; omega
    | some t => exact ⟨t,rfl⟩
  obtain ⟨last,finished⟩ := done
  rw [← List.take_append_drop i vs,sequence] at finished
  obtain ⟨t,pre,_⟩ := Option.bind_eq_some_iff.mp finished
  obtain ⟨n,count,_,_,bound,frame⟩ := prefix_bound (vs := vs) init pre
  have rep := outcome init (vs.take i)
  rw [pre] at rep
  refine ⟨t,n,pre,count,by simpa using bound,?_,?_⟩
  · simpa using FillHeap.readback rep.1
  · intro x far
    rw [frame x far]
    simp only [FillHeap.init,FillHeap.store]
    repeat' first | rfl | omega | split

/-- The same minimum and full-fill test applied to the merged contents. -/
def replay (p : Pool) (amount low : Nat) (full : Bool) (base : Nat) (m : Heap) :
    Option (Nat × Nat × List Write) := do
  if Pricing.down amount 1 (SwapArithmetic.Projection.inputTick p.cfg) ≠ amount then none else
    let totals := plan p.cfg ((keys p amount).map p.read) amount
    let t ← run base (FillHeap.init base m) (history p (keys p amount) amount)
    let used := amount - totals.remaining
    if used > 0 ∧ (full = true → used = amount) ∧ totals.output ≥ low then
      return (used,totals.output,← consume base t)
    else none

theorem swap (p : Pool) (amount low : Nat) (full : Bool) (base : Nat) (m : Heap) :
    replay p amount low full base m =
      (SwapExecution.execute p amount low full).map (fun r => (r.1,r.2,posted p amount)) := by
  let vs := history p (keys p amount) amount
  obtain ⟨t,_,done,_,_,read,_⟩ := planned base m p amount vs.length
  have exactRun : run base (FillHeap.init base m) vs = some t := by
    simpa [vs] using done
  have rows : consume base t = some (posted p amount) := by
    simpa [vs,(visits p (keys p amount) amount).2,SwapExecution.posted] using read
  by_cases aligned : Pricing.down amount 1 (SwapArithmetic.Projection.inputTick p.cfg) = amount <;>
    simp [aligned,replay,show run base (FillHeap.init base m) (history p (keys p amount) amount) =
      some t from exactRun,rows,SwapExecution.execute,SwapArithmetic.Projection.run]

end SoraSwap.FillBranches


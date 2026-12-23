import Std

/-!
The ordered DLMM links in one direction, using negated IDs for descending
order. Missing links read as the terminal sentinel. The list records live
keys in arbitrary order. We only constrain the links observable at a live
key, the active cursor and the initial sentinel. This allows a retired
active bin to keep its anchor while its price is absent.
-/
namespace SoraSwap.BinIndex

abbrev first : Int := -200001
abbrev last : Int := 200001

def InRange (x : Int) := first < x ∧ x < last

def Link (ids : List Int) (x y : Int) : Prop :=
  x < y ∧ (y = last ∨ y ∈ ids) ∧ ∀ z ∈ ids, x < z → y ≤ z

structure Valid (ids : List Int) (active : Int) (step : Int → Int) : Prop where
  cap : ids.length ≤ 64
  unique : ids.Nodup
  bounded : ∀ x ∈ ids, InRange x
  cursor : InRange active
  links : ∀ x, x = first ∨ x ∈ ids ∨ x = active → Link ids x (step x)

variable {ids : List Int} {a x y z p q : Int} {step : Int → Int}

theorem empty (ha : InRange a) : Valid [] a (fun _ => last) := by
  refine ⟨by decide, by simp, by simp, ha, ?_⟩
  intro x hx
  simp only [List.not_mem_nil, false_or] at hx
  rcases hx with rfl | rfl
  · simp [Link, first, last]
  · simp [Link, ha.2]

/-- The predecessor and successor returned by ensure_bin_indexed. -/
def Slot (ids : List Int) (y : Int) (pair : Int × Int) : Prop :=
  (pair.1 = first ∨ pair.1 ∈ ids) ∧ Link ids pair.1 pair.2 ∧
  pair.1 < y ∧ y < pair.2

def scan (step : Int → Int) (y : Int) : Nat → Int → Int × Int
  | 0, x => (x, step x)
  | n+1, x =>
    if step x < y then scan step y n (step x) else (x, step x)

private theorem search (h : Valid ids a step) (hy : InRange y) (fresh : y ∉ ids)
    {n : Nat} (rest : List Int) (room : rest.length ≤ n)
    (live : x = first ∨ x ∈ ids) (lt : x < y)
    (allKeys : ∀ k ∈ ids, x < k → k ∈ rest) :
    Slot ids y (scan step y n x) := by
  have small {b t : Int} (l : Link ids b t) (le : t ≤ y) : t ∈ ids := by
    rcases l.2.1 with big | mem
    · have := hy.2
      omega
    · exact mem
  induction n generalizing x rest with
  | zero =>
    have l := h.links x (live.imp_right Or.inl)
    have stop : y < step x := by
      apply Classical.byContradiction
      intro bad
      have k := allKeys _ (small l (by omega)) l.1
      have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at k
    exact ⟨live, l, lt, stop⟩
  | succ n ih =>
    have l := h.links x (live.imp_right Or.inl)
    rw [scan]
    split
    · rename_i next
      have mem := small l (by omega)
      have rem := allKeys _ mem l.1
      have room' : (rest.erase (step x)).length ≤ n := by
        rw [List.length_erase_of_mem rem]
        omega
      apply ih _ room' (.inr mem) next
      intro k hk later
      exact (List.mem_erase_of_ne (by omega)).2 (allKeys k hk (Int.lt_trans l.1 later))
    · have ne : step x ≠ y := fun eq => fresh (eq ▸ small l (Int.le_of_eq eq))
      exact ⟨live, l, lt, by omega⟩

theorem finds_slot (h : Valid ids a step) (hy : InRange y) (fresh : y ∉ ids) :
    Slot ids y (scan step y 64 first) :=
  search h hy fresh ids h.cap (.inl rfl) hy.1 (fun _ mem _ => mem)

def insertStep (ids : List Int) (a : Int) (step : Int → Int) (p y q x : Int) : Int :=
  if x = y then q
  else if x = p then y
  else if x = a ∧ a ∉ ids ∧ x < y ∧ y < step x then y else step x

private theorem between (s : Slot ids y (p,q)) :
    Link (y :: ids) y q := by
  obtain ⟨_, ⟨_, dest, bound⟩, left, right⟩ := s
  refine ⟨right, dest.imp_right (fun hz => List.mem_cons_of_mem _ hz), ?_⟩
  intro z hz hyz
  rcases List.mem_cons.mp hz with rfl | mem
  · omega
  · exact bound _ mem (Int.lt_trans left hyz)

private theorem closest (h : Valid ids a step)
    (live : x = first ∨ x ∈ ids) (prev : p = first ∨ p ∈ ids)
    (lx : Link ids x (step x)) (lp : Link ids p q)
    (xlt : x < y) (p_lt : p < y) (upper : y ≤ step x) (upper' : y ≤ q) : x = p := by
  have loX : first ≤ x := live.elim (fun e => by omega) (fun m => Int.le_of_lt (h.bounded x m).1)
  have loP : first ≤ p := prev.elim (fun e => by omega) (fun m => Int.le_of_lt (h.bounded p m).1)
  by_cases xp : x < p
  · rcases prev with rfl | mem
    · omega
    · have := lx.2.2 _ mem xp
      omega
  by_cases px : p < x
  · rcases live with rfl | mem
    · omega
    · have := lp.2.2 _ mem px
      omega
  omega

theorem insert_valid (h : Valid ids a step) (room : ids.length < 64)
    (hy : InRange y) (fresh : y ∉ ids)
    (s : Slot ids y (p,q)) :
    Valid (y :: ids) a (insertStep ids a step p y q) := by
  refine ⟨by simp; omega, List.nodup_cons.mpr ⟨fresh, h.unique⟩, ?_, h.cursor, ?_⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | old
    · exact hy
    · exact h.bounded _ old
  intro k hk
  unfold insertStep
  by_cases same : k = y
  · subst k
    rw [ite_eq_left rfl]
    exact between s
  rw [ite_eq_right same]
  obtain ⟨prev, lp, py, yq⟩ : (p = first ∨ p ∈ ids) ∧ Link ids p q ∧ p < y ∧ y < q := s
  simp only [List.mem_cons, same, false_or] at hk
  have l := h.links k hk
  by_cases prior : k = p
  · subst k
    rw [ite_eq_left rfl]
    refine ⟨py, .inr (by simp), ?_⟩
    intro t ht pt
    rcases List.mem_cons.mp ht with rfl | mem
    · omega
    · exact Int.le_trans (Int.le_of_lt yq) (lp.2.2 _ mem pt)
  rw [ite_eq_right prior]
  split
  · rename_i cursor
    refine ⟨cursor.2.2.1, .inr (by simp), ?_⟩
    intro t ht kt
    rcases List.mem_cons.mp ht with rfl | mem
    · omega
    · exact Int.le_trans (Int.le_of_lt cursor.2.2.2) (l.2.2 _ mem kt)
  · rename_i unchanged
    refine ⟨l.1, l.2.1.imp_right (fun hz => List.mem_cons_of_mem _ hz), ?_⟩
    intro t ht kt
    rcases List.mem_cons.mp ht with eq | mem
    · subst t
      apply Classical.byContradiction
      intro bad
      have closer : y < step k := by omega
      have live : k = first ∨ k ∈ ids := by
        rcases hk with start | old | rfl
        · exact .inl start
        · exact .inr old
        · exact .inr (Classical.byContradiction fun absent => unchanged ⟨rfl, absent, kt, closer⟩)
      exact prior (closest h live prev l lp kt py (by omega) (by omega))
    · exact l.2.2 _ mem kt

/-- Removing the active price keeps its link. Removing another price
updates the unregistered active cursor if it pointed at the retired bin. -/
def retireStep (ids : List Int) (a : Int) (step : Int → Int) (p y x : Int) : Int :=
  if x = p then step y
  else if x = y ∧ y ≠ a then last
  else if x = a ∧ a ∉ ids ∧ step x = y then step y else step x

private theorem bypass (h : Valid ids a step) (mem : y ∈ ids)
    (l : Link ids x (step x)) :
    Link (ids.erase y) x (if step x = y then step y else step x) := by
  split
  · rename_i hit
    have ly := h.links y (.inr (.inl mem))
    have xy : x < y := hit ▸ l.1
    refine ⟨Int.lt_trans xy ly.1, ?_, ?_⟩
    · exact ly.2.1.imp_right fun m => h.unique.mem_erase_iff.mpr ⟨Int.ne_of_gt ly.1, m⟩
    · intro k hk xk
      obtain ⟨ne, old⟩ := h.unique.mem_erase_iff.mp hk
      have le := l.2.2 k old xk
      exact ly.2.2 k old (by omega)
  · rename_i miss
    refine ⟨l.1, l.2.1.imp_right (fun m => (List.mem_erase_of_ne miss).mpr m), ?_⟩
    exact fun _ hk xk => l.2.2 _ (List.mem_of_mem_erase hk) xk

theorem retire_valid (h : Valid ids a step) (mem : y ∈ ids)
    (prev : p = first ∨ p ∈ ids) (atPrev : step p = y) :
    Valid (ids.erase y) a (retireStep ids a step p y) ∧
    (ids.erase y).length + 1 = ids.length := by
  have len := List.length_erase_of_mem mem
  have positive := List.length_pos_of_mem mem
  refine ⟨⟨by have := h.cap; omega, h.unique.erase _, ?_, h.cursor, ?_⟩, by omega⟩
  · exact fun _ hk => h.bounded _ (List.mem_of_mem_erase hk)
  intro k hk
  have old : k = first ∨ k ∈ ids ∨ k = a :=
    hk.imp_right (Or.imp_left List.mem_of_mem_erase)
  have l := h.links k old
  have result := bypass h mem l
  have lp : Link ids p y := atPrev ▸ h.links p (prev.imp_right Or.inl)
  suffices same : retireStep ids a step p y k = if step k = y then step y else step k by
    rw [same]
    exact result
  unfold retireStep
  have keep : ¬(k = y ∧ y ≠ a) := by
    rintro ⟨rfl, different⟩
    rcases hk with rfl | live | same
    · have := (h.bounded _ mem).1
      omega
    · exact (h.unique.mem_erase_iff.mp live).1 rfl
    · exact different same
  rw [ite_eq_right keep]
  by_cases here : k = p
  · subst k
    simp [atPrev]
  rw [ite_eq_right here]
  by_cases hit : step k = y
  · have live : k = a ∧ a ∉ ids := by
      have aux : ¬ (k = first ∨ k ∈ ids) := by
        intro candidate
        exact here (closest h candidate prev l lp (by rw [← hit]; exact l.1) lp.1 (by omega) (by omega))
      rcases old with start | registered | rfl
      · exact False.elim (aux (.inl start))
      · exact False.elim (aux (.inr registered))
      · exact ⟨rfl, fun hk => aux (.inr hk)⟩
    simp [live.1, live.2]
  · simp [hit]

/-- Traverse links starting immediately after a cursor. -/
def walk (step : Int → Int) : Nat → Int → List Int
  | 0, _ => []
  | n+1, x => if step x = last then [] else step x :: walk step n (step x)

private theorem ordered (h : Valid ids a step) (n : Nat)
    (live : x = first ∨ x ∈ ids ∨ x = a) :
    (walk step n x).Pairwise (· < ·) ∧ ∀ k ∈ walk step n x, k ∈ ids ∧ x < k := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    split
    · simp
    · rename_i later
      have l := h.links x live
      have mem := l.2.1.resolve_left later
      obtain ⟨tail, all⟩ := ih (.inr (.inl mem))
      refine ⟨List.pairwise_cons.mpr ⟨fun _ hk => (all _ hk).2, tail⟩, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | old
      · exact ⟨mem, l.1⟩
      · exact ⟨(all _ old).1, Int.lt_trans l.1 (all _ old).2⟩

private theorem reaches (h : Valid ids a step) {n : Nat} (rest : List Int)
    (room : rest.length ≤ n) (live : x = first ∨ x ∈ ids ∨ x = a)
    (allKeys : ∀ k ∈ ids, x < k → k ∈ rest)
    (mem : y ∈ ids) (xy : x < y) : y ∈ walk step n x := by
  induction n generalizing x rest with
  | zero =>
    have := allKeys _ mem xy
    have nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [nil] at this
  | succ n ih =>
    have l := h.links x live
    have bound := l.2.2 _ mem xy
    have below := (h.bounded y mem).2
    have ne : step x ≠ last := by omega
    rw [walk, ite_eq_right ne, List.mem_cons]
    by_cases found : y = step x
    · exact .inl found
    have m := l.2.1.resolve_left ne
    have left := allKeys _ m l.1
    have room' : (rest.erase (step x)).length ≤ n := by
      rw [List.length_erase_of_mem left]
      omega
    right
    apply ih _ room' (.inr (.inl m)) _ (by omega)
    intro k hk after
    exact (List.mem_erase_of_ne (by omega)).mpr (allKeys _ hk (Int.lt_trans l.1 after))

/-- A live active bin is visited first. An absent active bin serves only as a
cursor. The contract can stop at any prefix for impact, input or visit limits. -/
def candidates (ids : List Int) (a : Int) (step : Int → Int) :=
  if a ∈ ids then a :: walk step 64 a else walk step 64 a

theorem candidate_keys (h : Valid ids a step) :
    (candidates ids a step).Pairwise (· < ·) ∧
    (∀ k, k ∈ candidates ids a step ↔ k ∈ ids ∧ a ≤ k) := by
  obtain ⟨pairs, all⟩ := ordered h 64 (.inr (.inr rfl))
  have tail (k : Int) : k ∈ walk step 64 a ↔ k ∈ ids ∧ a < k :=
    ⟨all k, fun hk => reaches h ids h.cap (.inr (.inr rfl)) (fun _ m _ => m) hk.1 hk.2⟩
  unfold candidates
  split
  · rename_i active
    refine ⟨List.pairwise_cons.mpr ⟨fun _ hk => (all _ hk).2, pairs⟩, ?_⟩
    intro k
    rw [List.mem_cons, tail]
    constructor
    · rintro (rfl | ⟨m, gt⟩)
      · exact ⟨active, Int.le_refl _⟩
      · exact ⟨m, Int.le_of_lt gt⟩
    · rintro ⟨m, le⟩
      by_cases eq : k = a
      · exact .inl eq
      · exact .inr ⟨m, by omega⟩
  · rename_i absent
    refine ⟨pairs, ?_⟩
    intro k
    rw [tail]
    constructor
    · exact fun hk => ⟨hk.1, Int.le_of_lt hk.2⟩
    · rintro ⟨m, le⟩
      have ne : k ≠ a := fun eq => absent (eq ▸ m)
      exact ⟨m, by omega⟩

theorem no_revisits (h : Valid ids a step) {visited : List Int}
    (within : visited.Sublist (candidates ids a step)) : visited.Nodup := by
  have pairs := (candidate_keys h).1
  exact List.Nodup.sublist within (pairs.imp (fun lt => Int.ne_of_lt lt))

theorem candidate_capacity (h : Valid ids a step) :
    (candidates ids a step).length ≤ 64 := by
  have distinct := no_revisits h (List.Sublist.refl _)
  exact Nat.le_trans (distinct.length_le_of_subset (fun {k} m =>
    ((candidate_keys h).2 k |>.mp m).1)) h.cap

theorem move_cursor (h : Valid ids a step) (live : y ∈ ids) : Valid ids y step := by
  refine ⟨h.cap, h.unique, h.bounded, h.bounded y live, ?_⟩
  rintro k (start | known | rfl)
  · exact h.links k (.inl start)
  · exact h.links k (.inr (.inl known))
  · exact h.links k (.inr (.inl live))

/- The physical previous pointer of x is the negation of back (-x).
The descending sentinel's link is a ghost field for the greatest key. -/
def reflect (ids : List Int) := ids.map (fun k => -k)

@[simp] theorem reflected : -x ∈ reflect ids ↔ x ∈ ids := by
  simp [reflect]

private theorem erase_reflect : reflect (ids.erase y) = (reflect ids).erase (-y) := by
  induction ids with
  | nil => rfl
  | cons k ks ih =>
    by_cases eq : k = y
    · subst k
      simp [reflect]
    · have ne : -k ≠ -y := by omega
      simp only [reflect, List.map_cons, List.erase_cons_tail (b := k) (a := y) (by simpa using eq),
        List.erase_cons_tail (b := -k) (a := -y) (by simpa using ne)] at *
      rw [ih]

private theorem reverse_link
    (live : x = first ∨ x ∈ ids) (l : Link ids x y) :
    Link (reflect ids) (-y) (-x) := by
  obtain ⟨lt, _, nearest⟩ := l
  refine ⟨by omega, live.imp (fun e => by rw [e]; decide) (fun m => reflected.mpr m), ?_⟩
  intro k hk before
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
  by_cases after : x < j
  · have := nearest j hj after
    omega
  · omega

theorem reverse_slot (s : Slot ids y (p,q)) :
    Slot (reflect ids) (-y) (-q,-p) := by
  obtain ⟨live, l, py, yq⟩ : (p = first ∨ p ∈ ids) ∧ Link ids p q ∧ p < y ∧ y < q := s
  exact ⟨l.2.1.imp (fun e => by change -q = first; rw [e]) (fun m => reflected.mpr m),
    reverse_link live l, by change -q < -y; omega, by change -y < -p; omega⟩

variable {back : Int → Int}

structure Index (ids : List Int) (a : Int) (step back : Int → Int) : Prop where
  next : Valid ids a step
  previous : Valid (reflect ids) (-a) back

/-- Both lists are updated from the same forward scan. -/
theorem insert_both (h : Index ids a step back) (room : ids.length < 64)
    (hy : InRange y) (fresh : y ∉ ids) (found : scan step y 64 first = (p,q)) :
    Index (y :: ids) a (insertStep ids a step p y q)
      (insertStep (reflect ids) (-a) back (-q) (-y) (-p)) := by
  have s := finds_slot h.next hy fresh
  rw [found] at s
  have hy' : InRange (-y) := by unfold InRange first last at hy ⊢; omega
  exact ⟨insert_valid h.next room hy fresh s, insert_valid h.previous
    (by simpa [reflect] using room) hy' (by simpa using fresh) (reverse_slot s)⟩

private theorem points_back (h : Valid ids a step) (live : y ∈ ids)
    (l : Link (reflect ids) (-y) (back (-y))) :
    (-back (-y) = first ∨ -back (-y) ∈ ids) ∧ step (-back (-y)) = y := by
  have prev : -back (-y) = first ∨ -back (-y) ∈ ids := by
    rcases l.2.1 with e | m
    · left; rw [e]
    · right; exact reflected.mp (by simpa using m)
  have py := l.1
  have link := h.links _ (prev.imp_right Or.inl)
  have le := link.2.2 y live (by omega)
  refine ⟨prev, ?_⟩
  by_cases lt : step (-back (-y)) < y
  · have mem := link.2.1.resolve_left (by have := (h.bounded y live).2; omega)
    have nearest := l.2.2 _ (reflected.mpr mem) (by omega)
    have := link.1
    omega
  · omega

@[simp] theorem reflect_twice : reflect (reflect ids) = ids := by
  simp [reflect, Function.comp_def]

/-- Retirement uses the stored neighbors, even at either end or when
retiring the active bin. Neither reciprocal pointer is assumed. -/
theorem retire_both (h : Index ids a step back) (live : y ∈ ids) :
    Index (ids.erase y) a (retireStep ids a step (-back (-y)) y)
      (retireStep (reflect ids) (-a) back (-(step y)) (-y)) ∧
    (ids.erase y).length + 1 = ids.length := by
  have m := reflected.mpr live
  obtain ⟨lp, eq⟩ := points_back h.next live (h.previous.links _ (.inr (.inl m)))
  obtain ⟨lq, eq'⟩ := points_back (back := step) h.previous m
    (by simpa using h.next.links _ (.inr (.inl live)))
  simp only [Int.neg_neg] at lq eq'
  obtain ⟨forward, len⟩ := retire_valid h.next live lp eq
  refine ⟨⟨forward, ?_⟩, len⟩
  rw [erase_reflect]
  exact (retire_valid h.previous m lq eq').1

/-- One direction of governor_move_allowed. The target is below the
old active price in this orientation. The old active bin is checked if
live, the target itself is excluded. 'pays' includes the reserve floor
and the output tick at the scale selected for the direction. -/
def permits (step : Int → Int) (pays : Int → Bool) (a : Int) : Nat → Int → Bool
  | 0, _ => false
  | n+1, x =>
    if step x > a then true
    else if pays (step x) then false else permits step pays a n (step x)

private theorem permits_iff (h : Valid ids a step) (pays : Int → Bool)
    {n : Nat} (rest : List Int) (room : rest.length < n) (mem : x ∈ ids)
    (later : ∀ k ∈ ids, x < k → k ∈ rest) :
    permits step pays a n x = true ↔ ∀ k ∈ ids, x < k → k ≤ a → pays k = false := by
  induction n generalizing x rest with
  | zero => omega
  | succ n ih =>
    have link := h.links x (.inr (.inl mem))
    rw [permits]
    by_cases stop : step x > a
    · rw [ite_eq_left stop]
      refine ⟨?_, fun _ => rfl⟩
      intro _ k hk lt le
      have := link.2.2 k hk lt
      omega
    rw [ite_eq_right stop]
    have next := link.2.1.resolve_left (by have := h.cursor.2; omega)
    have crossed := later _ next link.1
    have room' : (rest.erase (step x)).length < n := by
      have := List.length_pos_of_mem crossed
      rw [List.length_erase_of_mem crossed]
      omega
    have tail := ih _ room' next (by
      intro k hk gt
      exact (List.mem_erase_of_ne (by omega)).mpr (later k hk (Int.lt_trans link.1 gt)))
    by_cases paid : pays (step x) = true
    · rw [ite_eq_left paid]
      constructor
      · intro bad; contradiction
      · intro all
        have := all _ next link.1 (by omega)
        simp [paid] at this
    rw [ite_eq_right paid, tail]
    constructor
    · intro all k hk gt le
      have := link.2.2 k hk gt
      by_cases eq : k = step x
      · simp [eq, paid]
      · exact all k hk (by omega) le
    · intro all k hk gt
      exact all k hk (Int.lt_trans link.1 gt)

/-- The governor can move to a registered target exactly when none of
the crossed prices can pay a tick. At capacity there are at most 63
other keys to check, leaving one iteration to detect the far boundary. -/
theorem governor (h : Valid ids a step) (pays : Int → Bool) (target : Int) :
    (target ∈ ids ∧ permits step pays a 64 target = true) ↔
    (target ∈ ids ∧ ∀ k ∈ ids, target < k → k ≤ a → pays k = false) := by
  by_cases live : target ∈ ids
  · have room : (ids.erase target).length < 64 := by
      have := h.cap
      rw [List.length_erase_of_mem live]
      omega
    rw [permits_iff h pays _ room live (by
      intro k hk gt
      exact (List.mem_erase_of_ne (by omega)).mpr hk)]
  · simp [live]

end SoraSwap.BinIndex

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmCalls
import SoraSwap.FarmAccrual

/-!
Exact rounding accounting for whole public farm calls. At a checkpoint, combining
the resized stake with everyone else costs at most one unit in the scaled
index. Subtract the previous combination and the discarded fractional
entitlement. Only the synchronized index, total stake, old position and
new stake enter that calculation. No change to farm execution is required.
-/
namespace SoraSwap.FarmPrecision
open Staking.Farm (Farm Index Position share scale sync accrue reset claim)
open Cohorts
open FarmLedger (gap liability required fresh)
open FarmCustody (Venue book)
open FarmCalls

def carry (i : Index) (other q : Nat) : Nat :=
  share i (other + q) - (share i other + share i q)

def delta (i : Index) (n : Nat) (p : Position) (q : Nat) : Int :=
  (carry i (n - p.stake) q : Int) - carry i (n - p.stake) p.stake -
    (pending i p % scale : Nat)

theorem carry_le (i : Index) (other q : Nat) : carry i other q ≤ 1 := by
  have := (FarmLedger.split_share i other q).2
  unfold carry
  omega

theorem exact_share (i : Index) (n : Nat) (p : Position) (q : Nat)
    (exactly : i.basis ∣ i.remainder * q) : delta i n p q ≤ 0 := by
  have noCarry : carry i (n - p.stake) q = 0 := by
    by_cases zero : i.basis = 0
    · simp [carry,share,zero]
    have pos := Nat.pos_of_ne_zero zero
    simp only [carry,share,Nat.mul_add,Nat.add_div pos,Nat.mod_eq_zero_of_dvd exactly,Nat.add_zero]
    split
    · have := Nat.mod_lt (i.remainder * (n - p.stake)) pos
      omega
    omega
  unfold delta
  rw [noCarry]
  omega

theorem zero_carry (i : Index) (n : Nat) (p : Position) (q : Nat)
    (zero : i.remainder = 0) : delta i n p q ≤ 0 :=
  exact_share _ _ _ _ (by simp [zero])

theorem unchanged (i : Index) (n : Nat) (p : Position) : delta i n p p.stake ≤ 0 := by
  unfold delta
  omega

theorem discarded (i : Index) (n : Nat) (p : Position) (q : Nat)
    (dust : 0 < pending i p % scale) : delta i n p q ≤ 0 := by
  have := carry_le i (n - p.stake) q
  unfold delta
  omega

theorem increase_iff (i : Index) (n : Nat) (p : Position) (q : Nat) :
    0 < delta i n p q ↔ carry i (n - p.stake) q = 1 ∧
      carry i (n - p.stake) p.stake = 0 ∧ pending i p % scale = 0 := by
  have := carry_le i (n - p.stake) q
  unfold delta
  omega

theorem sole (i : Index) (p : Position) (q : Nat) :
    delta i p.stake p q ≤ 0 := by
  apply Int.le_of_not_gt
  intro pos
  have one := ((increase_iff _ _ _ _).mp pos).1
  simp [carry,share] at one

theorem split_gap (i : Index) (l r : Book) (p : Position) :
    gap i (l ++ p :: r) = gap i (l ++ r) + carry i (total (l ++ r)) p.stake := by
  have floor := (fraction_gap i (l ++ r)).1
  have split := (FarmLedger.split_share i (total (l ++ r)) p.stake).1
  have eq : gap i (l ++ p :: r) =
      share i (total (l ++ r) + p.stake) - (fractions i (l ++ r) + share i p.stake) := by
    simp only [gap,total,fractions,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      Nat.add_comm,Nat.add_left_comm]
  rw [eq]
  unfold gap carry
  omega

theorem dust (i : Index) (n : Nat) (p : Position) (q : Nat) :
    value (accrue i n p).1 (updated i n p q) + pending i p % scale = value i p := by
  have eq := Nat.div_add_mod (pending i p) scale
  rw [Nat.mul_comm] at eq
  change Staking.Farm.earned i p * scale + pending i p % scale = pending i p at eq
  simp only [updated,value,reset,pending,Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  simp only [accrue,reset,Nat.add_mul]
  unfold pending at eq
  omega

private theorem idle (i j : Index) (ps : Book) (empty : total ps = 0) :
    assets j ps = assets i ps := by
  unfold assets
  congr 1
  apply List.map_congr_left
  intro x mem
  simp [value,pending,FarmAccrual.inactive x mem empty,share]

theorem checkpoint (i : Index) (n : Nat) (l r : Book) (p : Position) (q : Nat)
    (sum : n = total (l ++ p :: r)) :
    (liability (accrue i n p).1 (l ++ updated i n p q :: r) : Int) =
      liability i (l ++ p :: r) + delta i n p q := by
  have rest : n - p.stake = total (l ++ r) := by
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at sum ⊢
    omega
  have old := split_gap i l r p
  have newer := split_gap i l r (updated i n p q)
  rw [show (updated i n p q).stake = q from rfl] at newer
  let j := (accrue i n p).1
  have unaffected := FarmAccrual.untouched (i := i) l r sum
  have same : gap j (l ++ updated i n p q :: r) = gap i (l ++ updated i n p q :: r) := by
    rcases unaffected with eq | empty
    · unfold j
      rw [eq]
    rw [split_gap,split_gap]
    simp [carry,gap,empty,share]
  have loss : assets j (l ++ updated i n p q :: r) + pending i p % scale =
      assets i (l ++ p :: r) := by
    have untouched : assets j (l ++ r) = assets i (l ++ r) := by
      rcases unaffected with eq | empty
      · unfold j
        rw [eq]
      exact idle _ _ _ empty
    have each := dust i n p q
    simp only [j,assets,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at untouched ⊢
    omega
  dsimp only [j] at same loss
  unfold delta liability
  rw [rest]
  omega

variable {n : Nat} {v : Venue n} {initialLedger : Ledger.State n} {s t : Snapshot n}
  {r : Request n} {k : String} {c : Site n}

def table (store : Store n) : Book := book (rows store)

def exposure (s : Snapshot n) : Int :=
  (required s.farm (table s.positions) : Int) - (s.totals.funded * scale : Nat)

/-- Use exactly the pre-resize position and the post-sync index.
    A claim also checkpoints, discarding any fractional entitlement. -/
def change (v : Venue n) (s : Snapshot n) (r : Request n) : Int :=
  let i := (advance v s r.height).index
  let p := fun key => ((find key s.positions).map fun row => row.2.position).getD (fresh i)
  let cost := delta i s.totals.stake
  match r.action with
  | .stake key q => cost (p key) ((p key).stake + q)
  | .unstake key q => cost (p key) ((p key).stake - q)
  | .claim key => cost (p key) (p key).stake
  | _ => 0

def changes (v : Venue n) (s : Snapshot n) : List (Request n) → List Int
  | [] => []
  | r :: rest =>
    match attempt v s r with
    | none => changes v s rest
    | some t => change v s r :: changes v t rest

private theorem cursor (c : Site n) (key : String) (x : Fin n) (p : Position) :
    table (c.write key x p) = table c.left ++ p :: table c.right := by
  simp [table,rows_write,book]

private theorem gate {P : Prop} [Decidable P] {a : Option (Snapshot n)}
    (ok : (if P then a else none) = some t) : P ∧ a = some t := by
  split at ok
  · exact ⟨by assumption,ok⟩
  contradiction

private theorem posted {y : FarmJournal.Payment n} (ok : post v s y = some t) :
    exposure t = exposure s := by
  unfold post at ok
  obtain ⟨_,yes⟩ := gate ok
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp yes
  subst t
  rfl

private theorem stake_sum (past : Traced v initialLedger s) :
    s.totals.stake = total (table s.positions) := by
  obtain ⟨h,_⟩ := past
  exact (FarmLedger.valid (FarmCustody.projection h)).stake

private theorem sync_step (past : Traced v initialLedger s) {height : Nat}
    (forward : s.farm.slot ≤ height) (q : Nat) :
    (required (sync s.farm height v.rate s.totals.stake q) (table s.positions) : Int) -
      ((s.totals.funded + q) * scale : Nat) = exposure s := by
  obtain ⟨h,_⟩ := past
  have previous := FarmAccrual.synchronized (FarmCustody.projection h) height v.rate q forward
  unfold exposure table
  rw [previous,Nat.add_mul]
  omega

private theorem advanced (past : Traced v initialLedger s) (forward : s.farm.slot ≤ r.height) :
    (required (advance v s r.height) (table s.positions) : Int) -
      (s.totals.funded * scale : Nat) = exposure s := by
  simpa only [Nat.add_zero,advance] using sync_step past forward 0

private theorem changed (past : Traced v initialLedger s) (forward : s.farm.slot ≤ r.height)
    (c : Site n) (q : Nat)
    (before : table s.positions = table c.left ++ c.position :: table c.right ∨
      c = ⟨[],fresh (advance v s r.height).index,s.positions⟩)
    (key : String) :
    exposure (resize s (advance v s r.height) key r.caller c q) = exposure s +
      delta (advance v s r.height).index s.totals.stake c.position q := by
  have bound := advanced past forward
  have old : total (table s.positions) = total (table c.left ++ c.position :: table c.right) ∧
      required (advance v s r.height) (table s.positions) =
        required (advance v s r.height) (table c.left ++ c.position :: table c.right) := by
    rcases before with before | rfl
    · rw [before]; exact ⟨rfl,rfl⟩
    simp [table,book,rows,fresh,required,total,liability,assets,value,pending,gap,fractions,share]
  rw [old.2] at bound
  have cp := checkpoint (advance v s r.height).index s.totals.stake (table c.left) (table c.right)
    c.position q ((stake_sum past).trans old.1)
  simp only [exposure,resize,FarmLedger.move,cursor,required] at bound ⊢
  omega

theorem successful (past : Traced v initialLedger s) (ok : attempt v s r = some t) :
    exposure t = exposure s + change v s r := by
  unfold attempt at ok
  cases action : r.action with
  | syncSlot =>
    rw [action] at ok
    obtain ⟨forward,eq⟩ := gate ok
    cases eq
    simp only [change,action,Int.add_zero]
    exact advanced past forward
  | fundRewards q =>
    rw [action] at ok
    obtain ⟨⟨_,forward,_⟩,paid⟩ := gate ok
    rw [posted paid]
    simp only [change,action,Int.add_zero]
    exact sync_step past forward q
  | stake key q =>
    rw [action] at ok
    obtain ⟨⟨_,forward⟩,paid⟩ := gate ok
    cases hit : find key s.positions with
    | none =>
      simp only [hit] at paid
      rw [posted paid]
      simp only [change,action,hit,Option.map_none,Option.getD_none]
      exact changed past forward _ _ (.inr rfl) key
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      simp only [hit] at paid
      obtain ⟨_,yes⟩ := gate paid
      rw [posted yes]
      simp only [change,action,hit,Option.map_some,Option.getD_some]
      exact changed past forward _ _ (.inl (by rw [located hit,cursor])) key
  | unstake key q =>
    rw [action] at ok
    cases hit : find key s.positions with
    | none => simp [hit] at ok
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      simp only [hit] at ok
      obtain ⟨⟨_,_,forward,_⟩,paid⟩ := gate ok
      rw [posted paid]
      simp only [change,action,hit,Option.map_some,Option.getD_some]
      exact changed past forward _ _ (.inl (by rw [located hit,cursor])) key
  | claim key =>
    rw [action] at ok
    cases hit : find key s.positions with
    | none => simp [hit] at ok
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      simp only [hit] at ok
      obtain ⟨⟨_,forward⟩,paid⟩ := gate ok
      have cp := changed past forward c c.position.stake (.inl (by rw [located hit,cursor])) key
      rw [posted paid]
      simp only [change,action,hit,Option.map_some,Option.getD_some]
      rw [← cp]
      simp only [exposure,resize,FarmLedger.move,cursor,required,liability,claim_bound _ _ _ v.positive]
      simp [gap,total,fractions,claim]

theorem history (past : Traced v initialLedger s) (requests : List (Request n)) :
    exposure (run v s requests) = exposure s + (changes v s requests).sum := by
  induction requests generalizing s with
  | nil => simp [run,changes]
  | cons r rest ih =>
    change exposure (run v (commit v s r) rest) = _
    unfold commit
    rw [changes]
    cases accepted : attempt v s r with
    | none => exact ih past
    | some t =>
      have first := successful past accepted
      have later := ih (FarmCalls.successful past accepted).1
      simp only [Option.getD_some,List.sum_cons]
      omega

structure Covered (v : Venue n) (i : Ledger.State n) (s : Snapshot n) : Prop where
  funded : s.totals.distributed + FarmLedger.unpaid s.farm.index (table s.positions) +
    s.farm.budget ≤ s.totals.funded
  principal : i.balance v.principal v.treasury + total (table s.positions) ≤
    s.ledger.balance v.principal v.treasury
  reserve : i.balance v.reward v.treasury + s.farm.budget +
    FarmLedger.unpaid s.farm.index (table s.positions) +
    (if v.reward = v.principal then total (table s.positions) else 0) ≤
      s.ledger.balance v.reward v.treasury

theorem of_funding (past : Traced v initialLedger s)
    (funded : s.totals.distributed + FarmLedger.unpaid s.farm.index (table s.positions) +
      s.farm.budget ≤ s.totals.funded) :
    Covered v initialLedger s := by
  obtain ⟨h,_⟩ := past
  have valid := FarmLedger.valid (FarmCustody.projection h)
  have stake : s.totals.stake = total (table s.positions) := valid.stake
  have custody := valid.custody
  have treasury := FarmCustody.treasury h v.reward
  have reward : initialLedger.balance v.reward v.treasury + s.farm.budget +
      FarmLedger.unpaid s.farm.index (table s.positions) +
      (if v.reward = v.principal then total (table s.positions) else 0) ≤
        s.ledger.balance v.reward v.treasury := by
    by_cases same : v.reward = v.principal <;> simp [same] at treasury ⊢ <;> omega
  refine ⟨funded,?_,reward⟩
  by_cases same : v.principal = v.reward
  · simp [same] at reward ⊢
    omega
  exact Nat.le_of_eq (FarmCustody.principal h same).symm

theorem covered (past : Traced v initialLedger s) (bound : exposure s < (scale : Int)) :
    Covered v initialLedger s := by
  apply of_funding past
  obtain ⟨h,_⟩ := past
  have valid := FarmLedger.valid (FarmCustody.projection h)
  rw [valid.distributions]
  have floor := FarmLedger.whole s.farm.index (table s.positions)
  unfold exposure required liability scale at bound
  unfold scale at floor
  change FarmLedger.paid (table s.positions) + _ + _ ≤ _
  omega

/-- At any chosen prefix losses at earlier checkpoints can absorb later
    increases. The bound is in scaled units regardless of the number of resizes. -/
theorem reserve (v : Venue n) (i : Ledger.State n) (height : Nat) (requests : List (Request n))
    (bound : (changes v (initial i height) requests).sum < (scale : Int)) :
    Covered v i (run v (initial i height) requests) := by
  have start : Traced v i (initial i height) := ⟨_,.start height⟩
  have result := history start requests
  have opening : exposure (initial i height) = 0 := by
    simp [exposure,initial,required,liability,table,rows,book,assets,gap,fractions,total,share]
  rw [opening,Int.zero_add] at result
  exact covered (traced v i height requests).1 (by rw [result]; exact bound)

/-- Any number of checkpoints with nonpositive local changes suffices. -/
theorem local_reserve (v : Venue n) (i : Ledger.State n) (height : Nat) (requests : List (Request n))
    (safe : ∀ d ∈ changes v (initial i height) requests, d ≤ 0) :
    Covered v i (run v (initial i height) requests) := by
  apply reserve
  generalize changes v (initial i height) requests = ds at *
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have head := safe d List.mem_cons_self
    have tail := ih fun e mem => safe e (List.mem_cons_of_mem d mem)
    rw [List.sum_cons]
    omega

/-- Only a deposit can create a new position. Other requests may refer to
    arbitrary names, including absent positions. -/
def depositsTo (key : String) (r : Request n) : Prop :=
  match r.action with
  | .stake k _ => k = key
  | _ => True

def Single (key : String) (store : Store n) : Prop :=
  store = [] ∨ ∃ x p, store = [(key,x,p)]

private theorem positions {y : FarmJournal.Payment n} (ok : post v s y = some t) :
    t.positions = s.positions := by
  unfold post at ok
  obtain ⟨_,yes⟩ := gate ok
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp yes
  subst t
  rfl

private theorem singleton {key : String} (past : Traced v initialLedger s)
    (only : Single key s.positions) (x : Fin n) (hit : find k s.positions = some (x,c)) :
    s.totals.stake = c.position.stake ∧
      ∀ y p, Single key (c.write k y p) := by
  have sum := stake_sum past
  rcases only with empty | ⟨z,p,one⟩
  · simp [empty,find] at hit
  rw [one] at sum hit
  by_cases eq : k = key
  · subst k
    simp only [find,ite_true,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨by simpa [table,book,rows,total] using sum,fun y t => .inr ⟨y,t,rfl⟩⟩
  simp [find,eq] at hit

private theorem single_step {key : String} (past : Traced v initialLedger s)
    (only : Single key s.positions) (dest : depositsTo key r) (ok : attempt v s r = some t) :
    Single key t.positions ∧ change v s r ≤ 0 := by
  unfold attempt at ok
  cases action : r.action with
  | syncSlot =>
    rw [action] at ok
    obtain ⟨_,eq⟩ := gate ok
    cases eq
    exact ⟨only,by simp [change,action]⟩
  | fundRewards q =>
    rw [action] at ok
    obtain ⟨_,paid⟩ := gate ok
    rw [positions paid]
    exact ⟨only,by simp [change,action]⟩
  | stake k q =>
    simp only [depositsTo,action] at dest
    subst k
    rw [action] at ok
    obtain ⟨_,paid⟩ := gate ok
    cases hit : find key s.positions with
    | none =>
      have empty : s.positions = [] := by
        rcases only with yes | ⟨x,p,one⟩
        · exact yes
        simp [one,find] at hit
      have zero : s.totals.stake = 0 := by
        simpa [empty,table,book,rows,total] using stake_sum past
      simp only [hit] at paid
      rw [positions paid]
      constructor
      · simp [Single,resize,Site.write,empty]
      simp only [change,action,hit,Option.map_none,Option.getD_none,zero]
      exact sole _ (fresh (advance v s r.height).index) _
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      obtain ⟨total,stored⟩ := singleton past only owner hit
      simp only [hit] at paid
      obtain ⟨_,yes⟩ := gate paid
      rw [positions yes]
      refine ⟨stored _ _,?_⟩
      simp only [change,action,hit,Option.map_some,Option.getD_some,total]
      exact sole _ c.position _
  | unstake k q | claim k =>
    rw [action] at ok
    cases hit : find k s.positions with
    | none => simp [hit] at ok
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      obtain ⟨total,stored⟩ := singleton past only owner hit
      simp only [hit] at ok
      obtain ⟨_,yes⟩ := gate ok
      rw [positions yes]
      refine ⟨stored _ _,?_⟩
      simp only [change,action,hit,Option.map_some,Option.getD_some,total]
      exact sole _ c.position _

theorem single_position (v : Venue n) (i : Ledger.State n) (height : Nat) (requests : List (Request n))
    (key : String) (only : ∀ r ∈ requests, depositsTo key r) :
    Covered v i (run v (initial i height) requests) := by
  apply local_reserve
  have past : Traced v i (initial i height) := ⟨_,.start height⟩
  have empty : Single key (initial i height).positions := .inl rfl
  generalize initial i height = s at *
  induction requests generalizing s with
  | nil => simp [changes]
  | cons r rest ih =>
    rw [changes]
    have tail := ih fun e mem => only e (List.mem_cons_of_mem r mem)
    cases ok : attempt v s r with
    | none => exact tail s past empty
    | some t =>
      obtain ⟨next,head⟩ := single_step past empty (only r List.mem_cons_self) ok
      intro d mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact head
      exact tail t (FarmCalls.successful past ok).1 next d later

end SoraSwap.FarmPrecision

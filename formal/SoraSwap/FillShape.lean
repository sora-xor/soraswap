/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillBranches

/-!
An observer of a private DLMM fill list can forget its rows if it observes
only the header, capacity failure and the separately computed quote.
The five-store validator keeps this abstraction valid after further appends.
-/
namespace SoraSwap.FillShape

open FillHeap (Word Heap Represents addr store consume)
open FillBranches (Visit emitted run)
open SwapExecution (Write Pool keys)

variable {b k : Nat} {h t : Heap} {ws : List Write}

/-- Retain the existence of *typed* live rows even when their values are hidden. -/
def Valid (base : Nat) (mem : Heap) (n : Nat) : Prop :=
  ∃ rows, Represents base mem rows ∧ rows.length = n

theorem header (ok : Valid b h k) :
    h b = .raw k ∧ h (b+8) = .raw 64 ∧ k ≤ 64 ∧
    ∃ rows, consume b h = some rows ∧ rows.length = k := by
  obtain ⟨rows,rep,rfl⟩ := ok
  exact ⟨rep.count,rep.capacity,rep.live.2.1,rows,FillHeap.readback rep,rfl⟩

/-- Upper bounds on a length shared by conditional control paths. A bump
    counts one possible append regardless of the guard at execution time. -/
inductive Count where
  | known (n : Nat)
  | select (guard : Nat) (yes no : Count)
  | bump (guard : Nat) (prior : Count)

def upper : Count → Nat
  | .known n => n
  | .select _ y n => max (upper y) (upper n)
  | .bump _ p => upper p + 1

def eval (env : Nat → Bool) : Count → Nat
  | .known n => n
  | .select g y n => if env g then eval env y else eval env n
  | .bump g p => eval env p + (if env g then 1 else 0)

theorem bound (env : Nat → Bool) (n : Count) : eval env n ≤ upper n := by
  induction n with
  | known _ => exact Nat.le_refl _
  | select _ _ _ yes no => simp only [eval,upper]; split <;> omega
  | bump _ _ ih => simp only [eval,upper]; split <;> omega

/-- The erased shape is selected with the same guard as the two heaps.
    The heaps need neither the same length nor the same active values. -/
theorem joined {left right : Heap} {a d : Count} (env : Nat → Bool) (g : Nat)
    (yes : Valid b left (eval env a)) (no : Valid b right (eval env d)) :
    Valid b (FillBranches.merge b (env g) (eval env a) (eval env d) left right)
      (eval env (.select g a d)) := by
  obtain ⟨xs,hx,len⟩ := yes
  obtain ⟨ys,hy,size⟩ := no
  rw [eval,← len,← size]
  exact ⟨_,FillBranches.joined hx hy (env g),by split <;> rfl⟩

abbrev Stores := List (Nat × Word)

def writes (base n : Nat) (w : Write) : Stores :=
  [(addr base n 0,.integer w.key), (addr base n 1,.quantity w.base),
   (addr base n 2,.quantity w.quoteReserve), (addr base n 3,.quantity w.fee),
   (base,.raw (n+1))]

def applyStores (m : Heap) (ops : Stores) : Heap :=
  ops.foldl (fun s op => store s op.1 op.2) m

/-- Decode untrusted addresses and tags. The capacity check precedes all
    stores. The final store must publish exactly one additional row. -/
def check (base n : Nat) : Stores → Option Write
  | [(a,.integer i), (x,.quantity u), (y,.quantity v), (f,.quantity fee), (p,.raw next)] =>
    if n < 64 ∧ a = addr base n 0 ∧ x = addr base n 1 ∧ y = addr base n 2 ∧
        f = addr base n 3 ∧ p = base ∧ next = n+1 then some ⟨i,u,v,fee⟩ else none
  | _ => none

theorem accepted {ops : Stores} {w : Write} :
    check b k ops = some w ↔ k < 64 ∧ ops = writes b k w := by
  constructor
  · intro eq
    unfold check at eq
    split at eq
    · split at eq
      · rename_i good
        obtain ⟨lt,rfl,rfl,rfl,rfl,rfl,rfl⟩ := good
        cases eq
        exact ⟨lt,rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨lt,rfl⟩
    simp [check,writes,lt]

theorem preserves {ops : Stores} {w : Write} (ok : Valid b h k)
    (verified : check b k ops = some w) :
    Valid b (applyStores h ops) (k+1) ∧ FillHeap.Frame b (k+1) h (applyStores h ops) := by
  obtain ⟨ws,rep,rfl⟩ := ok
  obtain ⟨room,rfl⟩ := accepted.mp verified
  obtain ⟨m,done,next,frame⟩ := FillHeap.appended rep room w
  simp only [FillHeap.push,rep.count,room,ite_true,Option.some.injEq] at done
  subst m
  exact ⟨⟨_,next,List.length_append ..⟩,frame⟩

/-- The guard-independent bound justifies all four dynamic word addresses.
    This also covers the largest allowed base address. -/
theorem safe {n : Count} (env : Nat → Bool) (allocated : FillHeap.Allocated b)
    (small : upper n < 64) (j : Nat) (field : j < 4) :
    let i := eval env n
    b + 16 ≤ addr b i j ∧ addr b i j + 8 ≤ b + FillHeap.bytes ∧
      addr b i j < 2^64 ∧ i*32 < 2^63 := by
  have room := Nat.lt_of_le_of_lt (bound env n) small
  obtain ⟨_,a,c,d,e,_⟩ := FillHeap.address allocated room field
  exact ⟨a,c,d,e⟩

def observe (base : Nat) (mem : Heap) : Option Nat := do
  let .raw n := mem base | none
  let .raw 64 := mem (base+8) | none
  if n ≤ 64 then some n else none

theorem observed (ok : Valid b h k) : observe b h = some k := by
  obtain ⟨count,cap,small,_⟩ := header ok
  simp [observe,count,cap,small]

/-- Exact agreement for *every* suffix including rejected appends and
    arbitrarily many skips after reaching capacity. -/
theorem abstract_run (ok : Valid b h k) (vs : List Visit) :
    (run b h vs).bind (observe b) =
      if k + (emitted vs).length ≤ 64 then some (k + (emitted vs).length) else none := by
  obtain ⟨rows,rep,rfl⟩ := ok
  have info := FillBranches.outcome rep vs
  cases answer : run b h vs with
  | none =>
    rw [answer] at info
    exact (ite_eq_right (Nat.not_le.mpr info)).symm
  | some m =>
    rw [answer] at info
    have valid : Valid b m (rows.length + (emitted vs).length) :=
      ⟨_,info.1,List.length_append ..⟩
    exact (observed valid).trans (ite_eq_left (header valid).2.2.1).symm

def count : List Bool → Nat
  | [] => 0
  | x :: xs => if x then count xs + 1 else count xs

theorem guards (vs : List Visit) : (emitted vs).length = count (vs.map Visit.append) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases v with
    | mk g w => cases g <;> simp [emitted,count,ih]

def compile (prior : Count) : List Nat → Count
  | [] => prior
  | g :: gs => compile (.bump g prior) gs

theorem lengths (env : Nat → Bool) (prior : Count) (gs : List Nat) :
    upper (compile prior gs) = upper prior + gs.length ∧
    eval env (compile prior gs) = eval env prior + count (gs.map env) := by
  induction gs generalizing prior with
  | nil => simp [compile,count]
  | cons g gs ih =>
    obtain ⟨one,two⟩ := ih (.bump g prior)
    simp only [compile,one,two,upper,eval,List.length_cons,List.map_cons,count]
    cases env g <;> simp <;> omega

theorem predicts {prior : Count} (env : Nat → Bool) (gs : List Nat) (vs : List Visit)
    (ok : Valid b h (eval env prior)) (same : vs.map Visit.append = gs.map env) :
    let n := eval env (compile prior gs)
    (run b h vs).bind (observe b) = if n ≤ 64 then some n else none := by
  simp only [abstract_run ok,guards,same,(lengths env prior gs).2]

theorem hidden {a d : Heap} {xs ys : List Visit} (first : Valid b a k)
    (second : Valid b d k) (same : xs.map Visit.append = ys.map Visit.append) :
    (run b a xs).bind (observe b) = (run b d ys).bind (observe b) := by
  rw [abstract_run first,abstract_run second,guards,guards,same]

/-- An observer that uses the payload distinguishes two well formed
    lists with identical shape. In particular the fee cannot be erased
    from the swap's settlement side. -/
theorem fee_visible (base : Nat) (m : Heap) (x y : Nat) (diff : x ≠ y) :
    ∃ a d, Valid base a 1 ∧ Valid base d 1 ∧ observe base a = observe base d ∧
      consume base a ≠ consume base d := by
  obtain ⟨a,_,left,_⟩ := FillHeap.appended (FillHeap.empty base m) (by decide) ⟨0,1,2,x⟩
  obtain ⟨d,_,right,_⟩ := FillHeap.appended (FillHeap.empty base m) (by decide) ⟨0,1,2,y⟩
  have ha : Valid base a 1 := ⟨_,left,rfl⟩
  have hd : Valid base d 1 := ⟨_,right,rfl⟩
  refine ⟨a,d,ha,hd,(observed ha).trans (observed hd).symm,?_⟩
  simp [FillHeap.readback left,FillHeap.readback right,diff]

open SwapArithmetic.Projection (plan inputTick)

/-- Only append decisions and trade totals cross the abstraction boundary.
    The minimum-output and full-fill checks are independent of row contents. -/
def quote (p : Pool) (amount low : Nat) (full : Bool) (flags : List Bool) : Option Nat := do
  if Pricing.down amount 1 (inputTick p.cfg) ≠ amount then none else
    let totals := plan p.cfg ((keys p amount).map p.read) amount
    if count flags > 64 then none else
      let used := amount - totals.remaining
      if used > 0 ∧ (full = true → used = amount) ∧ totals.output ≥ low then
        some totals.output
      else none

theorem quote_exact (p : Pool) (amount low : Nat) (full : Bool) (vs : List Visit)
    (same : vs.map Visit.append =
      (FillBranches.history p (keys p amount) amount).map Visit.append) :
    quote p amount low full (vs.map Visit.append) =
      (SwapExecution.execute p amount low full).map Prod.snd := by
  have small : count (vs.map Visit.append) ≤ 64 := by
    rw [same,← guards,(FillBranches.visits p (keys p amount) amount).2]
    obtain ⟨_,_,rep,_⟩ := FillHeap.materialized p amount 16 (fun _ => .unused)
    exact rep.live.2.1
  simp [quote, Nat.not_lt.mpr small, SwapExecution.execute,SwapArithmetic.Projection.run]
  split <;> simp_all

theorem quote_swap (p : Pool) (amount low : Nat) (full : Bool) (base : Nat) (mem : Heap) :
    quote p amount low full ((FillBranches.history p (keys p amount) amount).map Visit.append) =
      (FillBranches.replay p amount low full base mem).map (fun x => x.2.1) := by
  rw [FillBranches.swap,quote_exact p amount low full _ rfl,Option.map_map]
  rfl

end SoraSwap.FillShape

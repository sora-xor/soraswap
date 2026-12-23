/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
Successful retention in the host's 64-bit output counters. A failed
measurement or limit check latches a refusal until rollback or reset.
A returned gas quote alone is not evidence of a retained instruction.
-/
namespace SoraSwap.CodeC10Retention

def maximum : Nat := 2^64 - 1
def overhead : Nat := 64
def sat (n : Nat) := min maximum n

structure Counts where
  items : Nat
  bytes : Nat
  deriving Repr, DecidableEq

def Below (limit : Counts) := limit.items < maximum ∧ limit.bytes < maximum
def Fits (limit used : Counts) := used.items ≤ limit.items ∧ used.bytes ≤ limit.bytes

def add (used : Counts) (payload : Nat) : Counts :=
  ⟨used.items + 1,used.bytes + (payload + overhead)⟩

def reserve (limit used : Counts) (payload : Nat) : Option Counts := do
  let room := limit.bytes - used.bytes
  guard (payload ≤ room - overhead)
  let count := sat (used.items + 1)
  guard (count ≤ limit.items)
  let bytes := sat (used.bytes + sat (sat payload + overhead))
  guard (bytes ≤ limit.bytes)
  return ⟨count,bytes⟩

structure Status where
  used : Counts
  refused : Bool
  deriving Repr, DecidableEq

/-- A missing measurement includes encoder failure or an interrupted
count. The caller can supply the full size even for an oversized item.
The bounded payload check is then the first test in reserve. -/
def attempt (limit : Counts) (before : Status) (measured : Option Nat) : Status :=
  if before.refused then before else
  match measured.bind (reserve limit before.used) with
  | none => ⟨before.used,true⟩
  | some next => ⟨next,false⟩

variable {limit used after : Counts} {s t : Status} {payload : Nat} {measured : Option Nat}

theorem small {x y : Nat} (bound : y < maximum) :
    sat x ≤ y ↔ x ≤ y := by
  by_cases h : x ≤ maximum
  · rw [sat,Nat.min_eq_right h]
  · rw [sat,Nat.min_eq_left (by omega)]
    omega

theorem within {x y : Nat} (bound : y < maximum) (cost : sat x ≤ y) :
    sat x = x := by
  exact Nat.min_eq_right (Nat.le_trans ((small bound).mp cost) (Nat.le_of_lt bound))

theorem size (finite : Below limit)
    (fit : sat (used.bytes + sat (sat payload + overhead)) ≤ limit.bytes) :
    sat (used.bytes + sat (sat payload + overhead)) = used.bytes + (payload + overhead) := by
  have h := (small finite.2).mp fit
  have inner : sat (sat payload + overhead) ≤ limit.bytes := by omega
  have full := (small finite.2).mp inner
  have raw : sat payload ≤ limit.bytes := by omega
  rw [within finite.2 fit,within finite.2 inner,within finite.2 raw]

theorem exact (finite : Below limit) :
    reserve limit used payload = some after ↔
      Fits limit (add used payload) ∧ after = add used payload := by
  simp [reserve,add,Fits,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨room,count,cost,rfl⟩
    rw [within finite.1 count,size finite cost]
    rw [size finite cost] at cost
    exact ⟨⟨(small finite.1).mp count,cost⟩,rfl⟩
  · rintro ⟨⟨count,cost⟩,rfl⟩
    have i := (small finite.1).mpr count
    have covered : sat (used.bytes + sat (sat payload + overhead)) ≤ limit.bytes := by
      have a : sat payload ≤ payload := Nat.min_le_right _ _
      have b : sat (sat payload + overhead) ≤ sat payload + overhead := Nat.min_le_right _ _
      exact (small finite.2).mpr (by omega)
    rw [within finite.1 i,size finite covered]
    exact ⟨by omega,count,cost,rfl⟩

theorem latched (closed : s.refused = true) :
    attempt limit s measured = s := by simp [attempt,closed]

theorem clean :
    (attempt limit s measured).refused = false ↔
      s.refused = false ∧ ∃ width next, measured = some width ∧
        reserve limit s.used width = some next ∧ (attempt limit s measured).used = next := by
  unfold attempt
  cases s with
  | mk used refused =>
    cases refused <;> cases measured <;> simp
    rename_i width
    cases reserve limit used width <;> simp

theorem denied (fail : (attempt limit s measured).refused = true) :
    (attempt limit s measured).used = s.used := by
  cases openS : s.refused <;> cases h : measured.bind (reserve limit s.used) <;>
    simp [attempt,openS,h] at fail ⊢

def cost (used : Counts) (widths : List Nat) : Counts :=
  ⟨used.items + widths.length,used.bytes + widths.sum + overhead * widths.length⟩

def run (limit : Counts) (s : Status) (sizes : List (Option Nat)) : Status :=
  sizes.foldl (attempt limit) s

theorem cons (used : Counts) (w : Nat) (ws : List Nat) :
    cost used (w :: ws) = cost (add used w) ws := by
  simp [cost,add,Nat.mul_succ]
  omega

theorem total (finite : Below limit) (initial : Fits limit s.used) (sizes : List (Option Nat)) :
    (run limit s sizes).refused = false ↔ s.refused = false ∧
      ∃ widths, sizes = widths.map some ∧ Fits limit (cost s.used widths) ∧
        (run limit s sizes).used = cost s.used widths := by
  induction sizes generalizing s with
  | nil => simp [run,cost,initial]
  | cons w ws ih =>
    change (run limit (attempt limit s w) ws).refused = false ↔ _
    have next : Fits limit (attempt limit s w).used := by
      cases h : (attempt limit s w).refused with
      | false =>
        obtain ⟨_,_,_,_,hit,eq⟩ := clean.mp h
        rw [eq,(exact finite |>.mp hit).2]
        exact (exact finite |>.mp hit).1
      | true => rwa [denied h]
    rw [ih next,clean]
    constructor
    · rintro ⟨⟨openS,p,t,rfl,hit,eq⟩,widths,rfl,fits,endAt⟩
      rw [eq,(exact finite |>.mp hit).2] at fits endAt
      exact ⟨openS,p::widths,rfl,by rw [cons]; exact fits,by rw [cons]; exact endAt⟩
    · rintro ⟨openS,_|⟨p,ps⟩,same,fits,endAt⟩
      · contradiction
      obtain ⟨rfl,rfl⟩ := List.cons.inj same
      rw [cons] at fits endAt
      have enough : Fits limit (add s.used p) := by
        simp only [Fits,cost] at fits
        exact ⟨by omega,by omega⟩
      have hit := (exact finite).mpr ⟨enough,rfl⟩
      have eq : attempt limit s (some p) = ⟨add s.used p,false⟩ := by
        simp [attempt,openS,hit]
      refine ⟨⟨openS,_,_,rfl,hit,by rw [eq]⟩,ps,rfl,?_,?_⟩
      · rw [eq]; exact fits
      · change (run limit (attempt limit s (some p)) (ps.map some)).used = _ at endAt
        rw [eq] at endAt ⊢
        exact endAt

theorem allows (finite : Below limit) (start : s.refused = false) {widths : List Nat}
    (enough : Fits limit (cost s.used widths)) :
    run limit s (widths.map some) = ⟨cost s.used widths,false⟩ := by
  induction widths generalizing s with
  | nil => simp [run,cost,← start]
  | cons w ws ih =>
    rw [cons] at enough ⊢
    have first : Fits limit (add s.used w) := by
      simp only [Fits,cost] at enough
      exact ⟨by omega,by omega⟩
    have hit := (exact finite).mpr ⟨first,rfl⟩
    have eq : attempt limit s (some w) = ⟨add s.used w,false⟩ := by
      simp [attempt,start,hit]
    change run limit (attempt limit s (some w)) (ws.map some) = _
    rw [eq]
    exact ih rfl enough

theorem budget (finite : Below limit) (initial : Fits limit s.used) (sizes : List (Option Nat)) :
    (run limit s sizes).refused = false ↔ s.refused = false ∧
      ∃ widths, sizes = widths.map some ∧ Fits limit (cost s.used widths) := by
  constructor
  · intro accepted
    obtain ⟨start,ws,same,enough,_⟩ := (total finite initial sizes).mp accepted
    exact ⟨start,ws,same,enough⟩
  · rintro ⟨start,ws,rfl,enough⟩
    rw [allows finite start enough]

end SoraSwap.CodeC10Retention

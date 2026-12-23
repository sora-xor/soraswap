/- SPDX-License-Identifier: Apache-2.0 -/
import NativeProgram
import NativeAuxiliary

/-!
Count mint instructions in the entire physical trace, including the
effects around each principal posting. A successful burn can change
supply while leaving the mint budget exhausted.
-/
namespace SoraSwap.NativeProgram

open Iroha (AssetDefId LedgerEvent Err)
open Iroha.Isi.Asset.Numeric (consume remaining Mintability)
open NativeDirect (Row segments)
open NativeEffects (trace principal)
open NativePosting (extras mark)
open NativeWallet (volume)

variable {w u v : Store} {c : Call} {r : Row} {d : AssetDefId}
  {cs ts : List Call} {rs ss : List Row} {spec : Iroha.NumericSpec}

theorem Step.once (h : Step w c r u) (standard : c.standard = true)
    (eq : r.segment.operation = .define d spec) : u.numeric.fam.mintability d = .once := by
  obtain ⟨a,i,space,rfl⟩ := h.registered d spec eq
  have live := h.policy d
  simp only [Call.standard,decide_eq_true_eq] at standard
  simpa only [eq,Evolves,ite_true,Call.grant,standard,Option.some.injEq] using live

theorem Executes.ok (h : Executes w cs rs v) : run w cs = .ok v := by
  induction h with
  | empty => rfl
  | cons first _ ih => rw [run,first.ok]; exact ih

theorem Executes.consistent (h : Executes w cs rs v) (start : w.consistent) :
    v.consistent := by
  induction h with
  | empty => exact start
  | cons first _ ih => exact ih first.consistent

theorem Executes.append (h : Executes w cs rs u) (k : Executes u ts ss v) :
    Executes w (cs ++ ts) (rs ++ ss) v := by
  induction h with
  | empty => exact k
  | cons first _ ih => exact .cons first (ih k)

theorem Executes.actors (h : Executes w cs rs v) : rs.map Row.actor = cs.map Call.actor := by
  induction h with
  | empty => rfl
  | cons first _ ih => simp only [List.map_cons,first.actor,ih]

theorem Executes.cut (h : Executes w cs rs v) {left right}
    (split : rs = left ++ r :: right) :
    ∃ pre c suffix x y, cs = pre ++ c :: suffix ∧ Executes w pre left x ∧
      Step x c r y ∧ Executes y suffix right v := by
  subst rs
  induction left generalizing w cs with
  | nil =>
    cases h with
    | cons first tail => exact ⟨[],_,_,_,_,rfl,.empty _,first,tail⟩
  | cons head left ih =>
    cases h with
    | cons first tail =>
      obtain ⟨pre,c,suffix,x,y,rfl,before,here,after⟩ := ih tail
      exact ⟨_ :: pre,c,suffix,x,y,rfl,.cons first before,here,after⟩

def mintAt (d : AssetDefId) : LedgerEvent → Nat
  | .mint key _ => if key.definition = d then 1 else 0
  | _ => 0

def mints (d : AssetDefId) (rs : List Row) := volume (mintAt d) (trace (segments rs))

theorem Executes.full (h : Executes w cs rs v) (d : AssetDefId) :
    mints d rs = volume (mintAt d) (principal (segments rs)) := by
  have zero (es : List LedgerEvent) (allowed : ∀ e ∈ es, NativeAuxiliary.Allowed e) :
      volume (mintAt d) es = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have head : mintAt d e = 0 := by
        have bound := allowed e (.head _)
        cases e <;> first | rfl | contradiction
      change mintAt d e + volume (mintAt d) es = 0
      rw [head,ih (fun x mem => allowed x (.tail _ mem))]
  have eq := NativePosting.split_volume (mintAt d) (mark (segments rs))
  rw [NativePosting.full_mark, NativePosting.selected_mark,zero _ (NativeAuxiliary.fenced
    h.history.segmented),Nat.add_zero] at eq
  exact eq

theorem Step.fixed (h : Step w c r u) (known : w.numeric.ledger.spec d = some spec) :
    u.numeric.ledger.spec d = some spec :=
  Native.specification_fixed (Executes.cons h (.empty _)).history.segmented.toBatch known

theorem Step.count (h : Step w c r u) (known : w.numeric.ledger.spec d = some spec) :
    (u.left d).map (· + mintAt d r.segment.operation) = w.left d := by
  have rule := h.policy d
  unfold Store.left
  cases op : r.segment.operation <;> rw [op] at rule
  case define id s =>
    have fresh := (h.fresh id s op).1
    have diff : id ≠ d := by intro eq; subst id; rw [known] at fresh; contradiction
    simp only [Evolves,ite_eq_right diff] at rule
    simp [mintAt,rule]
  case mint k q =>
    by_cases eq : k.definition = d
    · simp only [Evolves,ite_eq_left eq] at rule
      simp only [mintAt,ite_eq_left eq]
      generalize w.numeric.fam.mintability d = x at rule ⊢
      generalize u.numeric.fam.mintability d = y at rule ⊢
      cases x with
      | limited n => cases n <;> cases rule <;> rfl
      | _ => cases rule <;> rfl
    · simp only [Evolves,ite_eq_right eq] at rule
      simp [mintAt,eq,rule]
  all_goals simp only [Evolves] at rule; simp [mintAt,rule]

theorem Executes.budget (h : Executes w cs rs v) (known : w.numeric.ledger.spec d = some spec) :
    (v.left d).map (· + mints d rs) = w.left d := by
  rw [h.full]
  induction h with
  | empty => simp [volume,principal,segments]
  | @cons w u v c r cs rs first tail ih =>
    have eq := first.count known
    specialize ih (first.fixed known)
    rw [← eq,← ih]
    change (v.left d).map (· + (mintAt d r.segment.operation +
      volume (mintAt d) (principal (segments rs)))) = _
    cases v.left d <;> simp [Nat.add_comm,Nat.add_left_comm]

theorem Executes.finite (h : Executes w cs rs v) (known : w.numeric.ledger.spec d = some spec)
    {n} (limited : w.left d = some n) :
    ∃ k, v.left d = some k ∧ k + mints d rs = n := by
  have eq := (h.budget known).trans limited
  cases e : v.left d <;> rw [e] at eq
  · contradiction
  · exact ⟨_,rfl,Option.some.inj eq⟩

theorem Executes.one_use (h : Executes w cs rs v) (standard : cs.all Call.standard = true)
    {left right} (split : rs = left ++ r :: right)
    (installed : r.segment.operation = .define d spec) :
    mints d right ≤ 1 ∧ (mints d right = 1 → v.numeric.fam.mintability d = .never) := by
  obtain ⟨pre,c,post,x,y,rfl,_,here,after⟩ := h.cut split
  have app : c.standard = true := by
    simp only [List.all_append,List.all_cons,Bool.and_eq_true] at standard
    exact standard.2.1
  have initial : y.left d = some 1 := by rw [Store.left,here.once app installed]; rfl
  obtain ⟨n,last,count⟩ := after.finite (here.fresh d spec installed).2 initial
  refine ⟨by omega,fun used => ?_⟩
  have zero : n = 0 := by omega
  rw [zero,Store.left] at last
  cases op : v.numeric.fam.mintability d <;> rw [op] at last <;> cases last <;> rfl

/-- The initial finite or unrestricted grant of a new definition is
    determined by the decoded registration, even in a mixed batch. -/
theorem Step.granted (h : Step w c r u) (op : r.segment.operation = .define d spec) :
    u.left d = c.capacity := by
  have after := h.policy d
  simp only [op,Evolves,ite_true] at after
  rw [Call.capacity,← after]
  rfl

theorem Executes.granted (h : Executes w cs rs v) {left right}
    (split : rs = left ++ r :: right) (op : r.segment.operation = .define d spec) :
    ∃ pre c post x y, cs = pre ++ c :: post ∧ Executes w pre left x ∧
      Step x c r y ∧ Executes y post right v ∧
      (v.left d).map (· + mints d right) = c.capacity := by
  obtain ⟨pre,c,post,x,y,cut,first,here,last⟩ := h.cut split
  exact ⟨_,_,_,_,_,cut,first,here,last,(last.budget (here.fresh d spec op).2).trans (here.granted op)⟩

end SoraSwap.NativeProgram

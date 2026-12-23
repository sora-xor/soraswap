/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityLifecycle

/-! Within a signed transaction the lifecycle and monetary ordinals
advance independently. Replay with the original admission function.
Exact consumption rejects any unplanned fee or extra settlement. -/
namespace SoraSwap.QuantityTape
open StateRoot (Bytes)
open Ledger (Admit State Op step run)
open QuantityFact (monetary Fact read expected Balanced)
open QuantitySource (Plan Entry matchesPlan)
open QuantityLifecycle (Tables fresh Installed)
open KeyedAssets (Registry)

variable {n : Nat}

def count (ops : List (Op n)) := (ops.filter monetary).length

def registrations (ops : List (Op n)) := (ops.filter fun o => !monetary o).length

def agrees (r : Registry n) (b : Tables) (s t : State n) (o : Op n) (j : Nat)
    (raw : Fact Bytes) :=
  match b.final.image (r.definition o.asset), read raw with
  | some token,some fact =>
    decide (expected r s t o j raw.grant token = some fact)
  | _,_ => false

def scan (network : Bytes) (r : Registry n) (b : Tables) (p : Plan) (e : Entry)
    (auth : Admit n) (s : State n) (j k : Nat) : List (Op n) → Bool
  | [] => decide (j = e.effects.length)
  | o :: rest =>
    match step auth s o with
    | none => false
    | some t =>
      if monetary o then
        e.effects[j]?.any (agrees r b s t o j) &&
        scan network r b p e auth t (j+1) k rest
      else
        fresh network p e b (r.definition o.asset) k &&
        scan network r b p e auth t j (k+1) rest

def check (network : Bytes) (r : Registry n) (b : Tables) (p : Plan) (e : Entry)
    (auth : Admit n) (s : State n) (ops : List (Op n)) :=
  decide (p.lifecycleOrdinals.length = registrations ops) && matchesPlan p e &&
    scan network r b p e auth s 0 0 ops

structure Paid (r : Registry n) (b : Tables) (p : Plan) (e : Entry)
    (s t : State n) (o : Op n) (j : Nat) (raw : Fact Bytes) (fact : Fact Nat) : Prop where
  effect : e.effects[j]? = some raw
  route : p.route = e.route
  commitments : p.roots = e.statement.map QuantitySource.Statement.roots
  authorized : p.grants[j]? = some raw.grant
  ordinal : raw.ordinal = j
  original : read raw = some fact
  current : b.final.image (r.definition o.asset) = some raw.incarnation
  exact : expected r s t o j raw.grant raw.incarnation = some fact
  amount : 0 < fact.amount
  balanced : Balanced fact

def Accounted (network : Bytes) (r : Registry n) (b : Tables) (p : Plan) (e : Entry)
    (s t : State n) (o : Op n) (j k : Nat) :=
  if monetary o then ∃ raw fact, Paid r b p e s t o j raw fact
  else Installed network p e b (r.definition o.asset) k

variable {network : Bytes} {r : Registry n} {b : Tables} {p : Plan} {e : Entry}
  {s t : State n} {auth : Admit n} {ops left right : List (Op n)}
  {o : Op n} {j k : Nat}

theorem paid (plan : matchesPlan p e = true) (ran : step auth s o = some t)
    (hit : e.effects[j]?.any (agrees r b s t o j) = true) :
    ∃ raw fact, Paid r b p e s t o j raw fact := by
  cases eq : e.effects[j]? with
  | none => simp [eq] at hit
  | some raw =>
    obtain ⟨route,roots,grant⟩ := QuantitySource.approvedGrant plan eq
    simp only [eq,Option.any_some,agrees] at hit
    split at hit <;> try contradiction
    rename_i token fact live decoded
    have ok := of_decide_eq_true hit
    obtain ⟨_,ordinal,_,_,same,pos,bal⟩ := QuantityFact.funded ran ok
    obtain ⟨idx,_,_,inc,_⟩ := QuantityFact.original decoded
    rw [← inc.trans same] at ok live
    exact ⟨raw,fact,eq,route,roots,grant,idx.trans ordinal,decoded,live,ok,pos,bal⟩

theorem length (ok : scan network r b p e auth s j k ops = true) :
    j + count ops = e.effects.length := by
  induction ops generalizing s j k with
  | nil => simpa [scan,count] using ok
  | cons o rest ih =>
    simp only [scan] at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i yes
      have more := ih (Bool.and_eq_true_iff.mp ok).2
      simp [count,yes] at more ⊢
      omega
    · rename_i no
      have more := ih (Bool.and_eq_true_iff.mp ok).2
      simpa [count,no] using more

theorem locate (ok : scan network r b p e auth s j k (left ++ o :: right) = true)
    (plan : matchesPlan p e = true) :
    ∃ a z, run auth s left = some a ∧ step auth a o = some z ∧
      Accounted network r b p e a z o (j + count left) (k + registrations left) := by
  induction left generalizing s j k with
  | nil =>
    simp only [List.nil_append,scan] at ok
    split at ok <;> try contradiction
    rename_i t ran
    refine ⟨s,t,rfl,ran,?_⟩
    simp only [Accounted,count,registrations,List.filter_nil,List.length_nil,Nat.add_zero]
    split at ok
    · rename_i yes
      rw [ite_eq_left yes]
      exact paid plan ran (Bool.and_eq_true_iff.mp ok).1
    · rename_i no
      rw [ite_eq_right no]
      exact QuantityLifecycle.installed (Bool.and_eq_true_iff.mp ok).1
  | cons w rest ih =>
    simp only [List.cons_append,scan] at ok
    split at ok <;> try contradiction
    rename_i t ran
    split at ok <;> rename_i flag <;>
      obtain ⟨a,z,prior,done,seen⟩ := ih (Bool.and_eq_true_iff.mp ok).2 <;>
      refine ⟨a,z,by rw [run,ran]; exact prior,done,?_⟩ <;>
      simpa [count,registrations,flag,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seen

theorem position (ok : check network r b p e auth s (left ++ o :: right) = true) :
    ∃ a z, run auth s left = some a ∧ step auth a o = some z ∧
      Accounted network r b p e a z o (count left) (registrations left) := by
  obtain ⟨plan,body⟩ := Bool.and_eq_true_iff.mp ok
  simpa using locate body (Bool.and_eq_true_iff.mp plan).2

theorem select (h : j < count ops) :
    ∃ left o right, ops = left ++ o :: right ∧ monetary o = true ∧ count left = j := by
  induction ops generalizing j with
  | nil => simp [count] at h
  | cons o rest ih =>
    cases yes : monetary o with
    | false =>
      obtain ⟨l,y,z,part,kind,idx⟩ := ih (j := j) (by simpa [count,yes] using h)
      exact ⟨o :: l,y,z,by rw [part]; rfl,kind,by simpa [count,yes] using idx⟩
    | true =>
      cases j with
      | zero => exact ⟨[],o,rest,rfl,yes,rfl⟩
      | succ i =>
        obtain ⟨l,y,z,part,kind,idx⟩ := ih (j := i) (by simpa [count,yes] using h)
        exact ⟨o :: l,y,z,by rw [part]; rfl,kind,by simp [count,yes] at idx ⊢; exact idx⟩

/-- Every original, including a repeated equal payment, has a position
among successful authorized instructions. -/
theorem covered {raw : Fact Bytes} (ok : check network r b p e auth s ops = true)
    (hit : e.effects[j]? = some raw) :
    ∃ left o right a z fact, ops = left ++ o :: right ∧ monetary o = true ∧ count left = j ∧
      run auth s left = some a ∧ step auth a o = some z ∧ Paid r b p e a z o j raw fact := by
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  rw [← length (Bool.and_eq_true_iff.mp ok).2,Nat.zero_add] at bound
  obtain ⟨l,o,z,part,kind,idx⟩ := select bound
  rw [part] at ok
  obtain ⟨a,t,ran,stepOk,seen⟩ := position ok
  rw [Accounted,ite_eq_left kind,idx] at seen
  obtain ⟨x,f,paid⟩ := seen
  cases Option.some.inj (hit.symm.trans paid.effect)
  exact ⟨l,o,z,a,t,f,part,kind,idx,ran,stepOk,paid⟩

end SoraSwap.QuantityTape

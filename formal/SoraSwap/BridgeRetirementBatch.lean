/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRetirement

/-! A successful review covers the entire approved schedule in order.
No entry emits a local payment. A rejected review returns neither
partially consumed IDs nor partially reduced reserves. -/
namespace SoraSwap.BridgeRetirement
open BridgeClaims (units net feeUnits)
open Settlement (Registry)
variable {n : Nat} {execute : Execute n} {c : Registry n} {xor : Ledger.Asset} {s t u : Book n}
  {p : Permit n} {x : Item n} {ps qs : List (Permit n)} {xs ys : List (Item n)}

def burned (ps : List (Permit n)) := ps.map (fun p => p.payout.burn)
def messages (ps : List (Permit n)) := ps.map Permit.message
def total (ps : List (Permit n)) (k : Nat) :=
  (ps.map fun p => if k = p.key then units p.payout else 0).sum

inductive Trace (c : Registry n) (xor : Ledger.Asset) :
    Book n → List (Permit n) → List (Item n) → Book n → Prop where
  | nil (s : Book n) : Trace c xor s [] [] s
  | more {s t u : Book n} {p : Permit n} {x : Item n} {ps : List (Permit n)} {xs : List (Item n)} (one : Retired c xor s t p x)
      (rest : Trace c xor t ps xs u) : Trace c xor s (p :: ps) (x :: xs) u

theorem trace (ok : run (Settlement.settle c) c xor s ps xs = some t) :
    Trace c xor s ps xs t := by
  induction ps generalizing s xs with
  | nil =>
    cases xs with
    | nil => simp [run] at ok; subst s; exact .nil _
    | cons => simp [run] at ok
  | cons p ps ih =>
    cases xs with
    | nil => simp [run] at ok
    | cons x xs =>
      obtain ⟨u,head,rest⟩ := cons.mp ok
      exact .more (retired head) (ih rest)

theorem Trace.payouts (h : Trace c xor s ps xs t) :
    ps.map Permit.payout = xs.map Item.paid := by
  induction h with
  | nil => rfl
  | more one _ ih => simp [(assigned_iff.mp one.matched).1,ih]

theorem Trace.authorities (h : Trace c xor s ps xs t) :
    ∀ pair ∈ ps.zip xs, assigned c xor pair.1 pair.2 = true ∧
      pair.1.authority = pair.2.controls.proofAuthority ∧
      Settlement.operation c pair.2.call = none := by
  induction h with
  | nil => simp
  | more one _ ih =>
    intro pair mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨one.matched,one.authorized,one.noPacket⟩
    · exact ih _ tail

theorem Trace.cash (h : Trace c xor s ps xs t) :
    t.cash.ledger = s.cash.ledger ∧ t.cash.outbound = s.cash.outbound ∧
    t.cash.nextNonce = s.cash.nextNonce ∧ ∀ k, t.cash.locked k + total ps k = s.cash.locked k := by
  induction h with
  | nil => simp [total]
  | @more s t u p x ps xs one _ ih =>
    refine ⟨ih.1.trans one.balances,ih.2.1.trans one.outgoing.1,
      ih.2.2.1.trans one.outgoing.2,fun k => ?_⟩
    have before := one.debit k
    have after := ih.2.2.2 k
    change u.cash.locked k + ((if k = p.key then units p.payout else 0) + total ps k) = _
    omega

theorem Trace.burns (h : Trace c xor s ps xs t) :
    t.burns = (burned ps).reverse ++ s.burns ∧
    (burned ps).Nodup ∧ ∀ i ∈ burned ps, i ∉ s.burns := by
  induction h with
  | nil => simp [burned]
  | @more s t u p x ps xs one _ ih =>
    have fresh := one.burnFresh
    have tail := ih.2.2
    rw [one.burns] at tail
    have noSecond : p.payout.burn ∉ burned ps := fun member => tail _ member List.mem_cons_self
    change u.burns = (p.payout.burn :: burned ps).reverse ++ s.burns ∧
      (p.payout.burn :: burned ps).Nodup ∧ ∀ i ∈ p.payout.burn :: burned ps, i ∉ s.burns
    refine ⟨by simp [ih.1,one.burns],List.nodup_cons.mpr ⟨noSecond,ih.2.1⟩,?_⟩
    intro i member
    rcases List.mem_cons.mp member with rfl | rest
    · exact fresh
    · exact fun h => tail i rest (List.mem_cons_of_mem _ h)

theorem Trace.consumed (h : Trace c xor s ps xs t) :
    (∀ i, t.cash.consumed i = true ↔ i ∈ messages ps ∨ s.cash.consumed i = true) ∧
    (messages ps).Nodup ∧ ∀ i ∈ messages ps, s.cash.consumed i = false := by
  induction h with
  | nil => simp [BridgeRetirement.messages]
  | @more s t u p x ps xs one _ ih =>
    have noSecond : p.message ∉ messages ps := by
      intro member
      exact Bool.false_ne_true ((ih.2.2 _ member).symm.trans
        ((one.used _).mpr (.inl rfl)))
    refine ⟨?_,List.nodup_cons.mpr ⟨noSecond,ih.2.1⟩,?_⟩
    · intro i
      rw [ih.1,one.used]
      change _ ↔ i ∈ p.message :: messages ps ∨ _
      rw [List.mem_cons]
      grind
    · intro i member
      rcases List.mem_cons.mp member with rfl | rest
      · exact one.messageFresh
      · exact Bool.eq_false_iff.mpr fun used =>
          Bool.false_ne_true ((ih.2.2 i rest).symm.trans ((one.used i).mpr (.inr used)))

theorem Trace.noReuse {other : Registry n} {coin : Ledger.Asset}
    (first : Trace c xor s ps xs t) (second : Trace other coin t qs ys u) :
    (∀ i ∈ burned ps, i ∉ burned qs) ∧ (∀ i ∈ messages ps, i ∉ messages qs) := by
  constructor
  · intro i before after
    apply second.burns.2.2 i after
    rw [first.burns.1]
    exact List.mem_append_left _ (List.mem_reverse.mpr before)
  · intro i before after
    exact Bool.false_ne_true ((second.consumed.2.2 i after).symm.trans
      ((first.consumed.1 i).mpr (.inl before)))

theorem replay {other : Registry n} {coin : Ledger.Asset}
    (first : run (Settlement.settle c) c xor s ps xs = some t)
    (duplicate : (∃ i ∈ burned ps, i ∈ burned qs) ∨ (∃ i ∈ messages ps, i ∈ messages qs)) :
    review (Settlement.settle other) other coin t qs ys = (t,false) := by
  apply refused.mpr
  refine ⟨rfl,Option.eq_none_iff_forall_not_mem.mpr ?_⟩
  intro u pass
  obtain ⟨burn,msg⟩ := (trace first).noReuse (trace pass)
  rcases duplicate with ⟨i,a,b⟩|⟨i,a,b⟩
  · exact burn i a b
  · exact msg i a b

theorem append (aligned : ps.length = xs.length) :
    run execute c xor s (ps ++ qs) (xs ++ ys) =
      (run execute c xor s ps xs).bind fun u => run execute c xor u qs ys := by
  induction ps generalizing xs s with
  | nil => cases xs <;> simp_all [run]
  | cons p ps ih =>
    cases xs with
    | nil => simp at aligned
    | cons x xs =>
      simp only [List.cons_append,run,Option.bind_assoc]
      simp only [List.length_cons,Nat.succ.injEq] at aligned
      simp only [ih aligned]

theorem cut (ok : run (Settlement.settle c) c xor s ps xs = some t) (i : Nat) :
    ∃ u, Trace c xor s (ps.take i) (xs.take i) u ∧ Trace c xor u (ps.drop i) (xs.drop i) t := by
  have len := congrArg List.length (trace ok).payouts
  simp only [List.length_map] at len
  obtain ⟨u,pre,post⟩ := Option.bind_eq_some_iff.mp
    ((append (ps := ps.take i) (xs := xs.take i) (qs := ps.drop i) (ys := xs.drop i)
      (by simp [len])).symm.trans (by simpa using ok))
  exact ⟨u,trace pre,trace post⟩

theorem rollback (aligned : ps.length = xs.length)
    (pre : run execute c xor s ps xs = some t) (post : run execute c xor t qs ys = none) :
    review execute c xor s (ps ++ qs) (xs ++ ys) = (s,false) := by
  apply refused.mpr
  rw [append aligned,pre]
  exact ⟨rfl,post⟩

end SoraSwap.BridgeRetirement

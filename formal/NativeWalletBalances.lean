/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletCoverage

/-! Prefix balances without cumulative spend. A sufficient ceiling on
openings permits exact recovery of each prefix funding pair. -/
namespace SoraSwap.NativeWalletBalances
open FundingPlan (Flow join total empty close)
open NativeFundingView (answer)
open WalletRows (Covers)

variable {x : Flow} {ys : List Flow} {r t : Option (List Flow)} {q i m : Nat}

def retain (r : Option (List Flow)) : Option (List Flow) :=
  r.map (List.scanl join empty)

def atIndex (summary : Option (List Flow)) (i : Nat) :=
  summary.bind (fun rows => rows[i]?)

def read (summary : Option (List Flow)) (q i : Nat) :=
  answer (atIndex summary i) q

private theorem fold (ys : List Flow) (acc : Flow) :
    ys.foldl join acc = join acc (total id ys) := by
  induction ys generalizing acc with
  | nil => simp [total,join,empty]
  | cons y ys ih => rw [List.foldl_cons,ih,FundingPlan.associative]; rfl

theorem index (ys : List Flow) (i : Nat) :
    atIndex (retain (some ys)) i =
      if i ≤ ys.length then some (total id (ys.take i)) else none := by
  simp only [atIndex,retain,Option.map_some,Option.bind_some,List.getElem?_scanl,fold]
  simp [join,empty]

theorem correct (r : Option (List Flow)) (q i : Nat) :
    read (retain r) q i = (WalletRows.answer r q i).map Prod.fst := by
  cases r with
  | none => rfl
  | some ys =>
    rw [read,index]
    by_cases ok : i ≤ ys.length <;> simp [WalletRows.answer,answer,ok]

theorem ceiling (enough : Covers r m) (i : Nat) :
    ∀ a ∈ atIndex (retain r) i, a.need ≤ m := by
  intro a mem
  cases r with
  | none => contradiction
  | some ys =>
    rw [index] at mem
    split at mem
    · have eq : total id (ys.take i) = a := Option.some.inj mem
      subst a
      have limit := enough ys rfl
      rw [← List.take_append_drop i ys,FundingPlan.append] at limit
      exact (FundingPlan.funded.mp limit).1
    · contradiction

theorem recover (enough : Covers r m) (i : Nat) :
    NativeFundingView.recover (fun q => read (retain r) q i) m = atIndex (retain r) i :=
  NativeFundingView.recover_of_bound (ceiling enough i) fun _ _ => rfl

private theorem ext {u v : Option (List Flow)}
    (allowed : u.isSome = v.isSome) (same : ∀ i, atIndex u i = atIndex v i) : u = v := by
  cases u <;> cases v <;> simp_all only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    Bool.true_eq_false,Option.some.injEq]
  exact List.ext_getElem? same

theorem bounded (left : Covers r m) (right : Covers t m) :
    retain r = retain t ↔ ∀ q ≤ m, ∀ i, read (retain r) q i = read (retain t) q i := by
  refine ⟨fun same _ _ _ => by rw [same],fun same => ?_⟩
  apply ext
  · have initial := same 0 (Nat.zero_le _) 0
    rw [correct,correct,WalletRows.opening,WalletRows.opening] at initial
    cases r <;> cases t <;> simp_all only [retain,Option.map_some,Option.map_none,
      Option.isSome_some,Option.isSome_none,reduceCtorEq]
  · intro i
    rw [← recover left i]
    exact NativeFundingView.recover_of_bound (ceiling right i) fun q h => same q h i

theorem exact : retain r = retain t ↔ ∀ q i, read (retain r) q i = read (retain t) q i := by
  refine ⟨fun same _ _ => by rw [same],fun same => ?_⟩
  have left : Covers r (max (WalletRows.gross r) (WalletRows.gross t)) :=
    WalletRows.of_gross (Nat.le_max_left ..)
  exact (bounded left (WalletRows.of_gross (Nat.le_max_right ..))).mpr fun q _ i => same q i

theorem minimal {α β : Type} {u v : α} {rows : α → Option (List Flow)}
    {give : α → β} {query : β → Nat → Nat → Option Nat}
    (ok : ∀ z q i, query (give z) q i = (WalletRows.answer (rows z) q i).map Prod.fst)
    (same : give u = give v) : retain (rows u) = retain (rows v) := by
  apply exact.mpr
  intro q i
  rw [correct,correct,← ok,← ok,same]

/-- If two movements differ, their summaries can coincide only if the
prior surplus covers both debits and their net effects agree. -/
theorem collision (prior a b : Flow) :
    join prior a = join prior b ↔ a = b ∨
      (a.need ≤ prior.left ∧ b.need ≤ prior.left ∧ a.left + b.need = b.left + a.need) := by
  simp only [join,Flow.mk.injEq]
  rw [show a = b ↔ a.need = b.need ∧ a.left = b.left by cases a; cases b; simp]
  omega

theorem self (prior : Flow) (q : Nat) :
    join prior ⟨q,q⟩ = prior ↔ q ≤ prior.left := by
  cases prior
  simp only [join,Flow.mk.injEq]
  omega

open NativeFunding (payer vault)
open SignedFunding (unit)

def opening : Iroha.Ledger :=
  { NativeFunding.initial with
    bal := fun k => if k = payer then some (7 * unit) else none
    supply := fun d => if d = payer.definition then 7 * unit else 0 }

def history (q : Nat) : List Iroha.LedgerEvent :=
  [.move payer vault (7 * unit),.move vault vault (q * unit)]

def statement (q : Nat) := some (NativeWalletMovements.project vault (history q))

def replayed (q : Nat) :=
  (Iroha.replay (history q) opening).toOption.map
    (fun l => (l.bal payer,l.bal vault,l.supply payer.definition)) =
      some (none,some (7 * unit),7 * unit)

/-- The same account receives seven units and pays itself two or seven.
Both native replays succeed. Even all opening and index choices together
cannot separate these histories using just balance readings. -/
theorem distinct : replayed 2 ∧ replayed 7 ∧
    (∀ q i, read (retain (statement 2)) q i = read (retain (statement 7)) q i) ∧
    WalletRows.answer (statement 2) 0 2 = some (7 * unit,2 * unit) ∧
    WalletRows.answer (statement 7) 0 2 = some (7 * unit,7 * unit) ∧
    statement 2 ≠ statement 7 := by
  have same : retain (statement 2) = retain (statement 7) := by decide +kernel
  exact ⟨by unfold replayed; decide +kernel,by unfold replayed; decide +kernel,exact.mp same,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem length {zs : List Flow} (same : retain (some ys) = retain (some zs)) :
    ys.length = zs.length := by
  simpa [retain] using congrArg (Option.map List.length) same

theorem advance {a : Flow} (hit : ys[i]? = some a) :
    atIndex (retain (some ys)) i = some (total id (ys.take i)) ∧
    atIndex (retain (some ys)) (i+1) = some (join (total id (ys.take i)) a) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have one : total id [a] = a := by simp [total,join,empty]
  rw [index,index,ite_eq_left (Nat.le_of_lt lt),ite_eq_left (show i+1 ≤ ys.length from lt),List.take_add_one,hit]
  exact ⟨rfl,by rw [Option.toList_some,FundingPlan.append,one]⟩

theorem hidden {zs : List Flow} {a b : Flow}
    (same : retain (some ys) = retain (some zs)) (first : ys[i]? = some a) (second : zs[i]? = some b)
    (diff : a ≠ b) :
    ∃ prior, atIndex (retain (some ys)) i = some prior ∧ a.need ≤ prior.left ∧
      b.need ≤ prior.left ∧ a.left + b.need = b.left + a.need := by
  obtain ⟨start,stop⟩ := advance first
  obtain ⟨start',stop'⟩ := advance second
  rw [← same,start] at start'
  rw [← same,stop,← Option.some.inj start'] at stop'
  exact ⟨_,start,((collision _ _ _).mp (Option.some.inj stop')).resolve_left diff⟩

open NativeWalletMovements (keep delta project)
open Iroha (AssetKey LedgerEvent)

/-- Equal answers for all balance queries still disclose every non-self
amount. Distinct rows at the same position must both be self-transfers. -/
theorem only_self {k j : AssetKey} {es fs l r l' r' : List LedgerEvent} {e f : LedgerEvent}
    (same : retain (some (project k es)) = retain (some (project j fs)))
    (first : RetainedEvent.At (keep k) es i l e r)
    (second : RetainedEvent.At (keep j) fs i l' f r') (diff : delta k e ≠ delta j f) :
    ∃ prior p q, atIndex (retain (some (project k es))) i = some prior ∧
      0 < p ∧ 0 < q ∧ p ≠ q ∧ p ≤ prior.left ∧ q ≤ prior.left ∧
      e = .move k k p ∧ f = .move j j q := by
  obtain ⟨prior,pos,le,le',net⟩ := hidden same
    (NativeWalletMovements.row.mpr ⟨_,_,_,first,rfl⟩)
    (NativeWalletMovements.row.mpr ⟨_,_,_,second,rfl⟩) diff
  rcases NativeWalletMovements.kinds first.live with
    ⟨p,posP,hp⟩ | ⟨p,posP,hp⟩ | ⟨p,posP,move,hp⟩ <;>
    rcases NativeWalletMovements.kinds second.live with
      ⟨q,posQ,hq⟩ | ⟨q,posQ,hq⟩ | ⟨q,posQ,move',hq⟩ <;>
    rw [hp,hq] at net diff <;> rw [hp] at le <;> rw [hq] at le' <;>
    simp only [ne_eq,Flow.mk.injEq,true_and,and_true] at net diff le le' <;> try omega
  exact ⟨prior,p,q,pos,posP,posQ,by omega,le,le',move,move'⟩

theorem substitute {l tail : List Flow} {p q : Nat}
    (first : p ≤ (total id l).left) (second : q ≤ (total id l).left) :
    retain (some (l ++ ⟨p,p⟩ :: tail)) = retain (some (l ++ ⟨q,q⟩ :: tail)) := by
  have eq : l.foldl join empty = total id l := by rw [fold]; simp [join,empty]
  simp only [retain,Option.map_some,List.scanl_append,eq,List.scanl_cons,
    (self _ _).mpr first,(self _ _).mpr second]

end SoraSwap.NativeWalletBalances

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorDefinitions

/-!
An additional, fixed reservation per asset and account may coexist with
all operator allocations at that account. External batches are atomic.
Their credits count in the same batch as their debits. The optional
reservation guard is a host policy, separate from ordinary admission.
-/
namespace SoraSwap.CodeOperatorReserve
open CodeOperatorSelect (Registry)
open CodeOperatorDefinitions (effective positive)
open CodeOperatorHistory (Attempt)
open OperatorExecution (State Flow Sound Stable charged received owed)
open CodePolicy (Loaded)
open Ledger (Asset Op Admit)
open Accounting (sumFor)

variable {n m : Nat}

abbrev Reserve (n : Nat) := Asset → Fin n → Nat

def reserved (outside : Reserve n) (s : State n m) (a : Asset) (i : Fin n) :=
  owed s a i + outside a i

def Solvent (outside : Reserve n) (s : State n m) :=
  ∀ a i, reserved outside s a i ≤ s.ledger.balance a i

def free (outside : Reserve n) (s : State n m) (a : Asset) (i : Fin n) :=
  s.ledger.balance a i - reserved outside s a i

inductive Action (n m : Nat) where
  | operator (a : Attempt n m)
  | other (auth : Admit n) (ops : List (Op n))

inductive Effect (n : Nat) where
  | operator (flow : Flow n)
  | other (ops : List (Op n))

def spend (a : Asset) (i : Fin n) : Effect n → Nat
  | .operator f => charged a i f
  | .other ops => sumFor a (Ledger.debit i) ops

def income (a : Asset) (i : Fin n) : Effect n → Nat
  | .operator f => received a i f
  | .other ops => sumFor a (Ledger.credit i) ops

def supply (a : Asset) (change : Ledger.Action n → Nat) : Effect n → Nat
  | .operator _ => 0
  | .other ops => sumFor a change ops

def execute (file : CodeImage.File) (assets : Registry) (s : State n m) :
    Action n m → Option (State n m × Effect n)
  | .operator a => (CodeOperatorCommit.execute file assets a.ctx s a.call).map fun out =>
    (out.state,.operator out.receipt.flow)
  | .other auth ops => (Ledger.run auth s.ledger ops).map fun l =>
    ({s with ledger := l},.other ops)

def affordable (outside : Reserve n) (s : State n m) : Effect n → Bool
  | .operator (.deposit coin src _ q) => decide (q ≤ free outside s coin src)
  | .operator _ => true
  | .other ops => ops.all fun op => (List.finRange n).all fun i =>
    decide (sumFor op.asset (Ledger.debit i) ops ≤
      free outside s op.asset i + sumFor op.asset (Ledger.credit i) ops)

def step (file : CodeImage.File) (assets : Registry) (outside : Reserve n) (guarded : Bool)
    (s : State n m) (a : Action n m) :=
  (execute file assets s a).filter fun (_,e) => !guarded || affordable outside s e

def run (file : CodeImage.File) (assets : Registry) (outside : Reserve n) (guarded : Bool) :
    State n m → List (Action n m) → State n m × List (Option (Effect n))
  | s,[] => (s,[])
  | s,a :: xs =>
    let hit := step file assets outside guarded s a
    let tail := run file assets outside guarded ((hit.map Prod.fst).getD s) xs
    (tail.1,hit.map Prod.snd :: tail.2)

variable {x : Loaded} {assets : Registry} {outside : Reserve n} {s t : State n m}
  {a : Action n m} {e : Effect n} {guarded : Bool}

private theorem absent (coin : Asset) (f : Ledger.Action n → Nat) (ops : List (Op n))
    (missing : ∀ o ∈ ops, o.asset ≠ coin) : sumFor coin f ops = 0 := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have head := missing op (.head _)
    have tail := ih fun o h => missing o (.tail _ h)
    simp [sumFor] at tail
    simp [sumFor,head,tail]

theorem budget (outside : Reserve n) (s : State n m) (e : Effect n) :
    affordable outside s e = true ↔
      ∀ coin i, spend coin i e ≤ free outside s coin i + income coin i e := by
  cases e with
  | operator f =>
    cases f with
    | none | release => simp [affordable,spend,charged]
    | deposit coin src dst q =>
      simp only [affordable,spend,income,charged,received,OperatorExecution.amountAt,
        decide_eq_true_eq,Nat.add_zero]
      constructor
      · intro allow c i
        split
        · rename_i eq; rw [eq.1,eq.2]; exact allow
        · exact Nat.zero_le _
      · intro h; simpa using h coin src
  | other ops =>
    simp only [affordable,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,
      spend,income]
    constructor
    · intro h coin i
      by_cases present : ∃ o ∈ ops, o.asset = coin
      · obtain ⟨o,hit,rfl⟩ := present
        exact h o hit i
      · rw [absent coin _ ops (by simpa using present)]
        exact Nat.zero_le _
    · exact fun h o _ i => h o.asset i

structure Exact (assets : Registry) (outside : Reserve n) (s t : State n m)
    (effects : List (Effect n)) : Prop where
  sound : Sound (effective assets) t
  stable : Stable s t
  balance : ∀ coin i,
    t.ledger.balance coin i + reserved outside s coin i + (effects.map (spend coin i)).sum =
    s.ledger.balance coin i + reserved outside t coin i + (effects.map (income coin i)).sum
  supply : ∀ coin, t.ledger.supply coin + (effects.map (supply coin Ledger.destroyed)).sum =
    s.ledger.supply coin + (effects.map (supply coin Ledger.issued)).sum

private theorem issuance {l u : Ledger.State n} {ops : List (Op n)} {auth : Admit n}
    (coin : Asset) (ran : Ledger.run auth l ops = some u) :
    u.supply coin + sumFor coin Ledger.destroyed ops =
    l.supply coin + sumFor coin Ledger.issued ops := by
  induction ops generalizing l with
  | nil => cases ran; rfl
  | cons op rest ih =>
    rw [Ledger.run] at ran
    obtain ⟨w,paid,later⟩ := Option.bind_eq_some_iff.mp ran
    have tail := ih later
    by_cases eq : op.asset = coin
    · subst coin
      have one := (Ledger.exact_step paid).2.2
      simp only [sumFor,List.map_cons,List.sum_cons,ite_true] at tail ⊢
      omega
    · simpa [sumFor,eq,(Ledger.frame paid coin (Ne.symm eq)).2.1] using tail

theorem admitted (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (hit : execute x.file assets s a = some (t,e)) : Exact assets outside s t [e] := by
  cases a with
  | operator call =>
    obtain ⟨out,ran,pair⟩ := Option.map_eq_some_iff.mp hit
    cases pair
    rw [CodeOperatorDefinitions.posted ok] at ran
    have proof := OperatorExecution.preserves (positive assets) safe ran
    refine ⟨proof.sound,proof.stable,?_,by simp [supply,proof.supply]⟩
    intro coin i
    have flow := proof.flow coin i
    simp only [reserved,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spend,income]
    omega
  | other auth ops =>
    obtain ⟨l,ran,pair⟩ := Option.map_eq_some_iff.mp hit
    cases pair
    have backed := Ledger.batch_preserves auth ops safe.backed
    rw [Ledger.commit,ran,Option.getD_some] at backed
    refine ⟨⟨backed,safe.delay,safe.records⟩,fun _ r h => ⟨r,h,rfl,Nat.le_refl _⟩,?_,?_⟩
    · intro coin i
      have flow := (Accounting.exact_batch coin i ran).1
      simp only [reserved,owed,spend,income,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    · intro coin
      simpa [supply] using issuance coin ran

variable {effects : List (Effect n)}

theorem backed (exactRun : Exact assets outside s t effects) (held : Solvent outside s) :
    Solvent outside t ↔ ∀ coin i, (effects.map (spend coin i)).sum ≤
      free outside s coin i + (effects.map (income coin i)).sum := by
  unfold Solvent free
  exact forall_congr' fun coin => forall_congr' fun i => by
    have change := exactRun.balance coin i
    have prior := held coin i
    omega

theorem remaining (exactRun : Exact assets outside s t effects)
    (held : Solvent outside s) (last : Solvent outside t) (coin : Asset) (i : Fin n) :
    free outside t coin i + (effects.map (spend coin i)).sum =
      free outside s coin i + (effects.map (income coin i)).sum := by
  have before := held coin i
  have after := last coin i
  have delta := exactRun.balance coin i
  unfold free
  omega

theorem one (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (held : Solvent outside s) (hit : execute x.file assets s a = some (t,e)) :
    Solvent outside t ↔ affordable outside s e = true := by
  rw [budget]
  simpa using backed (admitted ok safe hit) held

theorem accepts (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (held : Solvent outside s) :
    step x.file assets outside true s a = some (t,e) ↔
      execute x.file assets s a = some (t,e) ∧ Solvent outside t := by
  simp only [step,Option.filter_eq_some_iff]
  constructor
  · rintro ⟨hit,check⟩
    exact ⟨hit,(one ok safe held hit).mpr check⟩
  · rintro ⟨hit,bound⟩
    exact ⟨hit,(one ok safe held hit).mp bound⟩

theorem rejects (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (held : Solvent outside s) :
    step x.file assets outside true s a = none ↔
      execute x.file assets s a = none ∨
        ∃ t e, execute x.file assets s a = some (t,e) ∧ ¬ Solvent outside t := by
  cases hit : execute x.file assets s a with
  | none => simp [step,hit]
  | some p =>
    obtain ⟨t,e⟩ := p
    simp [step,hit,one ok safe held hit]

theorem rollback (failed : step x.file assets outside guarded s a = none)
    (xs : List (Action n m)) :
    let tail := run x.file assets outside guarded s xs
    run x.file assets outside guarded s (a :: xs) = (tail.1,none :: tail.2) := by
  simp [run,failed]

theorem compose {u : State n m} (head : Exact assets outside s t [e])
    (tail : Exact assets outside t u effects) :
    Exact assets outside s u (e :: effects) := by
  refine ⟨tail.sound,?_,?_,?_⟩
  · intro i r seen
    obtain ⟨y,hit,terms,last⟩ := head.stable i r seen
    obtain ⟨z,found,same,later⟩ := tail.stable i y hit
    exact ⟨z,found,same.trans terms,Nat.le_trans last later⟩
  · intro coin i
    have one := head.balance coin i
    have rest := tail.balance coin i
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at one ⊢
    omega
  · intro coin
    have one := head.supply coin
    have rest := tail.supply coin
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at one ⊢
    omega

def settled (results : List (Option (Effect n))) := results.filterMap id

theorem mixed (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (outside : Reserve n) (guarded : Bool) (xs : List (Action n m)) :
    let result := run x.file assets outside guarded s xs
    Exact assets outside s result.1 (settled result.2) ∧
      result.2.length = xs.length ∧
      (guarded = true → Solvent outside s → Solvent outside result.1) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨⟨safe,fun _ r h => ⟨r,h,rfl,Nat.le_refl _⟩,fun _ _ => rfl,fun _ => rfl⟩,
      rfl,fun _ h => h⟩
  | cons a xs ih =>
    cases hit : step x.file assets outside guarded s a with
    | none =>
      obtain ⟨exactTail,length,protection⟩ := ih safe
      simp only [rollback hit,settled,List.filterMap_cons,id_eq,List.length_cons,length]
      exact ⟨exactTail,trivial,protection⟩
    | some p =>
      obtain ⟨u,e⟩ := p
      have done := (Option.filter_eq_some_iff.mp hit).1
      have head := admitted (outside := outside) ok safe done
      obtain ⟨tail,length,protection⟩ := ih head.sound
      simp only [run,hit,Option.map_some,Option.getD_some,settled,List.filterMap_cons,
        id_eq,List.length_cons,length]
      refine ⟨compose head tail,trivial,?_⟩
      rintro rfl held
      exact protection rfl ((accepts ok safe held).mp hit).2

theorem protectedRun (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (held : Solvent outside s) (xs : List (Action n m)) :
    let result := run x.file assets outside true s xs
    Solvent outside result.1 ∧ Sound (effective assets) result.1 ∧
      (∀ coin i, free outside result.1 coin i +
        ((settled result.2).map (spend coin i)).sum =
        free outside s coin i + ((settled result.2).map (income coin i)).sum) := by
  obtain ⟨exactRun,_,protect⟩ := mixed ok safe outside true xs
  have last := protect rfl held
  exact ⟨last,exactRun.sound,remaining exactRun held last⟩

theorem finalBudget (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (held : Solvent outside s) (xs : List (Action n m)) :
    let result := run x.file assets outside false s xs
    Solvent outside result.1 ↔ ∀ coin i, ((settled result.2).map (spend coin i)).sum ≤
      free outside s coin i + ((settled result.2).map (income coin i)).sum :=
  backed (mixed ok safe outside false xs).1 held

def Funded (file : CodeImage.File) (assets : Registry) (outside : Reserve n)
    (s : State n m) (xs : List (Action n m)) :=
  ∀ left a right, xs = left ++ a :: right →
    let pre := (run file assets outside false s left).1
    ∀ t e, execute file assets pre a = some (t,e) → affordable outside pre e = true

theorem each (ok : CodeOperatorImage.Checked x) (safe : Sound (effective assets) s)
    (held : Solvent outside s) (xs : List (Action n m)) :
    (∀ left right, xs = left ++ right →
      Solvent outside (run x.file assets outside false s left).1) ↔
      Funded x.file assets outside s xs := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro _ left a right eq
      cases left <;> contradiction
    · intro _ left right eq
      cases left <;> first | exact held | contradiction
  | cons a xs ih =>
    let hit := execute x.file assets s a
    let next := ((hit.map Prod.fst).getD s)
    have state (ys : List (Action n m)) :
        (run x.file assets outside false s (a :: ys)).1 =
        (run x.file assets outside false next ys).1 := by
      simp [run,step,next,hit]
      cases execute x.file assets s a <;> rfl
    have sound : Sound (effective assets) next := by
      unfold next hit
      cases done : execute x.file assets s a with
      | none => exact safe
      | some p =>
        obtain ⟨u,e⟩ := p
        exact (admitted (outside := outside) ok safe done).sound
    have eq : Solvent outside next ↔
        ∀ t e, execute x.file assets s a = some (t,e) → affordable outside s e = true := by
      unfold next hit
      cases done : execute x.file assets s a with
      | none => exact ⟨by intro _ _ _ h; contradiction,fun _ => held⟩
      | some p =>
        obtain ⟨u,e⟩ := p
        simpa using one ok safe held done
    constructor
    · intro all
      have now : Solvent outside next := by
        have h := all [a] xs rfl
        rw [state] at h
        exact h
      have rest := (ih sound now).mp (by
        intro l r h
        simpa only [state] using all (a :: l) r (by rw [h]; rfl))
      intro l b r h
      cases l with
      | nil => cases h; exact eq.mp now
      | cons head l =>
        simp only [List.cons_append,List.cons.injEq] at h
        obtain ⟨same,restList⟩ := h
        subst head
        rw [state]
        exact rest l b r restList
    · intro budget left right h
      cases left with
      | nil => exact held
      | cons head left =>
        simp only [List.cons_append,List.cons.injEq] at h
        obtain ⟨same,restList⟩ := h
        subst head
        rw [state]
        have now := eq.mpr (budget [] _ _ rfl)
        refine (ih sound now).mpr ?_ left right restList
        intro l b r e
        simpa only [state] using budget (a :: l) b r (by rw [e]; rfl)

end SoraSwap.CodeOperatorReserve

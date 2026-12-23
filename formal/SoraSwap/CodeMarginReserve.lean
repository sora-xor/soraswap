/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginScale

/-!
A fixed outside reservation can share the collateral vault, the owner's
wallet or any other account. The optional guard is a host policy on
atomic batches. Net accounting applies even to unguarded, insolvent runs.
-/
namespace SoraSwap.CodeMarginReserve
open CodeMarginHistory (Attempt packet)
open MarginExecution (Config State Sound counted outstanding Owners)
open MarginExecution.Projection (valid put)
open Ledger (Asset Admit Op)
open Accounting (sumFor)

variable {n m : Nat}

abbrev Reserve (n : Nat) := Asset → Fin n → Nat

def atVault (c : Config n) (coin : Asset) (i : Fin n) (q : Nat) :=
  if coin = c.asset ∧ i = c.vault then q else 0

def reserved (c : Config n) (outside : Reserve n) (s : State n m) (coin : Asset) (i : Fin n) :=
  atVault c coin i (outstanding s.account) + outside coin i

def Solvent (c : Config n) (outside : Reserve n) (s : State n m) :=
  ∀ coin i, reserved c outside s coin i ≤ s.ledger.balance coin i

def free (c : Config n) (outside : Reserve n) (s : State n m) (coin : Asset) (i : Fin n) :=
  s.ledger.balance coin i - reserved c outside s coin i

inductive Action (n m : Nat) where
  | margin (a : Attempt n m)
  | other (auth : Admit n) (ops : List (Op n))

structure Effect (n : Nat) where
  ops : List (Op n)
  placed : Nat
  released : Nat

/-- Receipts record actual ledger operations separately from the change
in reserved funds. A self-transfer may release a positive reservation. -/
def receipt (c : Config n) (s t : State n m) (a : Attempt n m) : Effect n :=
  let prior := counted (s.account a.id)
  let post := counted (t.account a.id)
  ⟨packet c s a, post - prior, prior - post⟩

def spend (c : Config n) (coin : Asset) (i : Fin n) (e : Effect n) :=
  sumFor coin (Ledger.debit i) e.ops + atVault c coin i e.placed

def income (c : Config n) (coin : Asset) (i : Fin n) (e : Effect n) :=
  sumFor coin (Ledger.credit i) e.ops + atVault c coin i e.released

def supply (coin : Asset) (change : Ledger.Action n → Nat) (e : Effect n) :=
  sumFor coin change e.ops

def execute (c : Config n) (s : State n m) : Action n m → Option (State n m × Effect n)
  | .margin a => (CodeMarginHistory.execute c s a).map fun t => (t,receipt c s t a)
  | .other auth ops => (Ledger.run auth s.ledger ops).map fun l =>
    ({s with ledger := l},⟨ops,0,0⟩)

def affordable (c : Config n) (outside : Reserve n) (s : State n m) (e : Effect n) :=
  (c.asset :: e.ops.map Op.asset).all fun coin => (List.finRange n).all fun i =>
    decide (spend c coin i e ≤ free c outside s coin i + income c coin i e)

def step (c : Config n) (outside : Reserve n) (guarded : Bool) (s : State n m) (a : Action n m) :=
  (execute c s a).filter fun (_,e) => !guarded || affordable c outside s e

def run (c : Config n) (outside : Reserve n) (guarded : Bool) :
    State n m → List (Action n m) → State n m × List (Option (Effect n))
  | s,[] => (s,[])
  | s,a :: xs =>
    let hit := step c outside guarded s a
    let tail := run c outside guarded ((hit.map Prod.fst).getD s) xs
    (tail.1,hit.map Prod.snd :: tail.2)

variable {c : Config n} {outside : Reserve n} {s t : State n m}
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

theorem budget (c : Config n) (outside : Reserve n) (s : State n m) (e : Effect n) :
    affordable c outside s e = true ↔
      ∀ coin i, spend c coin i e ≤ free c outside s coin i + income c coin i e := by
  simp only [affordable,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  constructor
  · intro h coin i
    by_cases present : coin ∈ c.asset :: e.ops.map Op.asset
    · exact h coin present i
    · simp only [List.mem_cons,List.mem_map,not_or,not_exists,not_and] at present
      simp [spend,atVault,present.1,absent coin _ e.ops present.2]
  · exact fun h coin _ i => h coin i

structure Exact (c : Config n) (outside : Reserve n) (s t : State n m)
    (effects : List (Effect n)) : Prop where
  backed : Ledger.Backed s.ledger → Ledger.Backed t.ledger
  balance : ∀ coin i,
    t.ledger.balance coin i + reserved c outside s coin i + (effects.map (spend c coin i)).sum =
    s.ledger.balance coin i + reserved c outside t coin i + (effects.map (income c coin i)).sum
  supply : ∀ coin, t.ledger.supply coin + (effects.map (supply coin Ledger.destroyed)).sum =
    s.ledger.supply coin + (effects.map (supply coin Ledger.issued)).sum

theorem changes (hit : execute c s a = some (t,e)) :
    (∃ auth, Ledger.run auth s.ledger e.ops = some t.ledger) ∧
    outstanding t.account + e.released = outstanding s.account + e.placed := by
  cases a with
  | margin call =>
    obtain ⟨u,ran,pair⟩ := Option.map_eq_some_iff.mp hit
    cases pair
    refine ⟨⟨call.auth,CodeMarginHistory.successful ran⟩,?_⟩
    have away (j) (ne : j ≠ call.id) : t.account j = s.account j := by
      cases method : call.method with
      | penalty p =>
        obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change (CodeMarginHistory.penalty method ran).2
        rfl
      | account op =>
        obtain ⟨_,_,_,records,_⟩ := MarginExecution.unpack (CodeMarginHistory.acted method ran)
        simp [records,put,ne]
    have sums := Ledger.sum_change (fun j => counted (t.account j)) (fun j => counted (s.account j))
      call.id (fun j h => by rw [away j h]) _ (List.nodup_finRange m) (List.mem_finRange call.id)
    change outstanding t.account + counted (s.account call.id) =
      outstanding s.account + counted (t.account call.id) at sums
    simp only [receipt]
    omega
  | other auth ops =>
    obtain ⟨l,ran,pair⟩ := Option.map_eq_some_iff.mp hit
    cases pair
    exact ⟨⟨auth,ran⟩,rfl⟩

theorem admitted (hit : execute c s a = some (t,e)) : Exact c outside s t [e] := by
  obtain ⟨⟨auth,ran⟩,change⟩ := changes hit
  refine ⟨?_,?_,?_⟩
  · intro safe
    simpa [Ledger.commit,ran] using Ledger.batch_preserves auth e.ops safe
  · intro coin i
    have flow := (Accounting.exact_batch coin i ran).1
    simp only [reserved,atVault,spend,income,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split <;> omega
  · intro coin
    simpa [supply] using (Accounting.exact_batch coin c.vault ran).2

variable {effects : List (Effect n)}

theorem backed (exactRun : Exact c outside s t effects) (held : Solvent c outside s) :
    Solvent c outside t ↔ ∀ coin i, (effects.map (spend c coin i)).sum ≤
      free c outside s coin i + (effects.map (income c coin i)).sum := by
  unfold Solvent free
  exact forall_congr' fun coin => forall_congr' fun i => by
    have change := exactRun.balance coin i
    have prior := held coin i
    omega

theorem remaining (exactRun : Exact c outside s t effects)
    (held : Solvent c outside s) (last : Solvent c outside t) (coin : Asset) (i : Fin n) :
    free c outside t coin i + (effects.map (spend c coin i)).sum =
      free c outside s coin i + (effects.map (income c coin i)).sum := by
  have before := held coin i
  have after := last coin i
  have delta := exactRun.balance coin i
  unfold free
  omega

theorem one (held : Solvent c outside s) (hit : execute c s a = some (t,e)) :
    Solvent c outside t ↔ affordable c outside s e = true := by
  rw [budget]
  simpa using backed (admitted hit) held

theorem accepts (held : Solvent c outside s) :
    step c outside true s a = some (t,e) ↔
      execute c s a = some (t,e) ∧ Solvent c outside t := by
  simp only [step,Option.filter_eq_some_iff]
  constructor
  · rintro ⟨hit,check⟩
    exact ⟨hit,(one held hit).mpr check⟩
  · rintro ⟨hit,bound⟩
    exact ⟨hit,(one held hit).mp bound⟩

theorem rejects (held : Solvent c outside s) :
    step c outside true s a = none ↔
      execute c s a = none ∨
        ∃ t e, execute c s a = some (t,e) ∧ ¬ Solvent c outside t := by
  cases hit : execute c s a with
  | none => simp [step,hit]
  | some p =>
    obtain ⟨t,e⟩ := p
    simp [step,hit,one held hit]

theorem rollback (failed : step c outside guarded s a = none)
    (xs : List (Action n m)) :
    let tail := run c outside guarded s xs
    run c outside guarded s (a :: xs) = (tail.1,none :: tail.2) := by
  simp [run,failed]

theorem compose {u : State n m} (head : Exact c outside s t [e])
    (tail : Exact c outside t u effects) :
    Exact c outside s u (e :: effects) := by
  refine ⟨tail.backed ∘ head.backed,?_,?_⟩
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

theorem mixed (c : Config n) (s : State n m) (outside : Reserve n) (guarded : Bool) (xs : List (Action n m)) :
    let result := run c outside guarded s xs
    Exact c outside s result.1 (settled result.2) ∧
      result.2.length = xs.length ∧
      (guarded = true → Solvent c outside s → Solvent c outside result.1) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨⟨id,fun _ _ => rfl,fun _ => rfl⟩,
      rfl,fun _ h => h⟩
  | cons a xs ih =>
    cases hit : step c outside guarded s a with
    | none =>
      obtain ⟨exactTail,length,protection⟩ := ih s
      simp only [rollback hit,settled,List.filterMap_cons,id_eq,List.length_cons,length]
      exact ⟨exactTail,trivial,protection⟩
    | some p =>
      obtain ⟨u,e⟩ := p
      have done := (Option.filter_eq_some_iff.mp hit).1
      have head := admitted (outside := outside) done
      obtain ⟨tail,length,protection⟩ := ih u
      simp only [run,hit,Option.map_some,Option.getD_some,settled,List.filterMap_cons,
        id_eq,List.length_cons,length]
      refine ⟨compose head tail,trivial,?_⟩
      rintro rfl held
      exact protection rfl ((accepts held).mp hit).2

theorem protectedRun (held : Solvent c outside s) (xs : List (Action n m)) :
    let result := run c outside true s xs
    Solvent c outside result.1 ∧
      (∀ coin i, free c outside result.1 coin i +
        ((settled result.2).map (spend c coin i)).sum =
        free c outside s coin i + ((settled result.2).map (income c coin i)).sum) := by
  obtain ⟨exactRun,_,protect⟩ := mixed c s outside true xs
  have last := protect rfl held
  exact ⟨last,remaining exactRun held last⟩

theorem finalBudget (held : Solvent c outside s) (xs : List (Action n m)) :
    let result := run c outside false s xs
    Solvent c outside result.1 ↔ ∀ coin i, ((settled result.2).map (spend c coin i)).sum ≤
      free c outside s coin i + ((settled result.2).map (income c coin i)).sum :=
  backed (mixed c s outside false xs).1 held

def Funded (c : Config n) (outside : Reserve n)
    (s : State n m) (xs : List (Action n m)) :=
  ∀ left a right, xs = left ++ a :: right →
    let pre := (run c outside false s left).1
    ∀ t e, execute c pre a = some (t,e) → affordable c outside pre e = true

theorem each (held : Solvent c outside s) (xs : List (Action n m)) :
    (∀ left right, xs = left ++ right →
      Solvent c outside (run c outside false s left).1) ↔
      Funded c outside s xs := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro _ left a right eq
      cases left <;> contradiction
    · intro _ left right eq
      cases left <;> first | exact held | contradiction
  | cons a xs ih =>
    let hit := execute c s a
    let next := ((hit.map Prod.fst).getD s)
    have state (ys : List (Action n m)) :
        (run c outside false s (a :: ys)).1 =
        (run c outside false next ys).1 := by
      simp [run,step,next,hit]
      cases execute c s a <;> rfl
    have eq : Solvent c outside next ↔
        ∀ t e, execute c s a = some (t,e) → affordable c outside s e = true := by
      unfold next hit
      cases done : execute c s a with
      | none => exact ⟨by intro _ _ _ h; contradiction,fun _ => held⟩
      | some p =>
        obtain ⟨u,e⟩ := p
        simpa using one held done
    constructor
    · intro all
      have now : Solvent c outside next := by
        have h := all [a] xs rfl
        rw [state] at h
        exact h
      have rest := (ih now).mp (by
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
        refine (ih now).mpr ?_ left right restList
        intro l b r e
        simpa only [state] using budget (a :: l) b r (by rw [e]; rfl)

variable {b : Attempt n m} {sc : Asset → Nat}

def depositCost (a : Attempt n m) : Nat :=
  match a.method with
  | .account (.deposit q) => q
  | _ => 0

private theorem nonvault (cfg : valid c) (safe : Sound c s) (ran : CodeMarginHistory.execute c s b = some t)
    (i : Fin n) (apart : i ≠ c.vault) :
    s.ledger.balance c.asset i ≤ t.ledger.balance c.asset i +
      (if i = b.actor then depositCost b else 0) := by
  cases meth : b.method with
  | penalty =>
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change (CodeMarginHistory.penalty meth ran).2
    exact Nat.le_add_right _ _
  | account call =>
    have hit := CodeMarginHistory.acted meth ran
    simp only [depositCost,meth]
    cases call with
    | deposit q =>
      have paid := (MarginExecution.deposit hit).2.2.2.2
      have amount := ((Ledger.exact_step paid).2.1 i).2
      simp [Ledger.debit,Ledger.credit,apart] at amount
      exact Nat.le_of_eq amount.symm
    | approve =>
      obtain ⟨_,_,_,_,_,eq⟩ := MarginExecution.approved hit
      simp [eq]
    | lock =>
      obtain ⟨_,_,_,_,_,_,eq⟩ := MarginExecution.locked hit
      simp [eq]
    | release =>
      obtain ⟨_,_,_,_,_,_,eq⟩ := MarginExecution.released hit
      simp [eq]
    | withdraw =>
      obtain ⟨_,_,_,_,_,_,_,paid⟩ := MarginExecution.withdrawn cfg hit
      have flow := ((Ledger.exact_step paid).2.1 i).2
      simp [Ledger.debit,apart] at flow
      simp [flow]
    | liquidate =>
      obtain ⟨_,_,_,_,_,_,paid⟩ := MarginExecution.liquidated cfg safe hit
      split at paid
      · have flow := ((Ledger.exact_step paid).2.1 i).2
        simp [Ledger.debit,apart] at flow
        simp [flow]
      · simp [← Option.some.inj paid]

/-- For a successful margin attempt the only extra guard is the
depositor's own free balance. Controller, vault and owner may overlap
as far as allowed by the contract. -/
theorem marginBudget (cfg : valid c) (safe : Sound c s) (held : Solvent c outside s)
    (policy : CodeMarginHistory.Precise c b) (ran : CodeMarginHistory.execute c s b = some t) :
    affordable c outside s (receipt c s t b) = true ↔
      depositCost b ≤ free c outside s c.asset b.actor := by
  have hit : execute c s (.margin b) = some (t,receipt c s t b) := by simp [execute,ran]
  rw [← one held hit]
  constructor
  · intro last
    cases meth : b.method with
    | penalty => simp [depositCost,meth]
    | account call =>
      have work := CodeMarginHistory.acted meth ran
      cases call with
      | deposit q =>
        obtain ⟨_,_,apart,_,paid⟩ := MarginExecution.deposit work
        have flow := ((Ledger.exact_step paid).2.1 b.actor).2
        have bound := last c.asset b.actor
        simp [Ledger.credit,Ledger.debit,apart] at flow
        simp [free,reserved,atVault,apart,depositCost,meth] at bound ⊢
        omega
      | _ => simp [depositCost,meth]
  · intro limit coin i
    have prior := held coin i
    by_cases same : coin = c.asset
    · subst coin
      by_cases vault : i = c.vault
      · subst i
        have change := CodeMarginHistory.surplus cfg safe ran
        have sound := CodeMarginHistory.preserves cfg safe policy
        simp only [CodeMarginHistory.commit,ran,Option.getD_some] at sound
        have funded := sound.custody
        simp only [reserved,atVault,true_and,ite_true,CodeMarginHistory.free] at change prior ⊢
        omega
      · have flow := nonvault cfg safe ran i vault
        simp [reserved,atVault,vault] at prior ⊢
        by_cases eq : i = b.actor
        · subst i
          simp [free,reserved,atVault,vault] at limit flow
          omega
        · simp [eq] at flow
          exact Nat.le_trans prior flow
    · have frame : t.ledger.balance coin = s.ledger.balance coin := by
        have transfer := CodeMarginScale.transfers c s b
        simp only [CodeMarginHistory.posted,ran,Option.isSome_some,ite_true] at transfer
        have paid := CodeMarginHistory.successful ran
        rcases transfer with silent | ⟨src,dst,q,_,ops⟩
        · rw [silent,Ledger.run] at paid
          rw [← Option.some.inj paid]
        · rw [ops,Ledger.run] at paid
          obtain ⟨l,settled,done⟩ := Option.bind_eq_some_iff.mp paid
          rw [Ledger.run] at done
          rw [← Option.some.inj done]
          exact (Ledger.frame settled coin same).2.2
      simpa [reserved,atVault,same,frame] using prior

/-- Zero collateral generates no payment. A positive self-transfer
still has to be admitted, but only the reserve changes. -/
theorem seizure (cfg : valid c) (safe : Sound c s) (held : Solvent c outside s)
    (policy : CodeMarginHistory.Precise c b) (meth : b.method = .account .liquidate)
    (ran : CodeMarginHistory.execute c s b = some t) :
    let q := counted (s.account b.id)
    let e := receipt c s t b
    step c outside true s (.margin b) = some (t,e) ∧ e.placed = 0 ∧ e.released = q ∧
      (q = 0 → e.ops = [] ∧ t.ledger = s.ledger) ∧
      (q > 0 → e.ops = [⟨c.asset,.transfer c.vault c.controller q⟩]) ∧
      (c.vault = c.controller → t.ledger.balance c.asset = s.ledger.balance c.asset) ∧
      free c outside t c.asset c.vault = free c outside s c.asset c.vault +
        (if c.vault = c.controller then q else 0) := by
  have funded := (marginBudget cfg safe held policy ran).mpr (by simp [depositCost,meth])
  obtain ⟨x,old,_,_,next,ops,zero,alias⟩ := CodeMarginHistory.liquidated cfg safe meth ran
  have surplus := CodeMarginHistory.surplus cfg safe ran
  have prior := held c.asset c.vault
  simp only [CodeMarginHistory.retired,meth,CodeMarginHistory.free,old,counted,
    Option.map_some,Option.getD_some] at surplus
  simp only [reserved,atVault,true_and,ite_true] at prior
  refine ⟨by simp [step,execute,ran,funded],?_,?_,?_,?_,alias,?_⟩
  · simp [receipt,next,counted]
  · simp [receipt,next,counted]
  · simp only [receipt,old,counted,Option.map_some,Option.getD_some,ops]
    intro h
    exact ⟨by simp [h],zero h⟩
  · simp [receipt,old,counted,ops]
    omega
  · simp [free,reserved,atVault,old,counted]
    omega

def enforce (sc : Asset → Nat) : Action n m → Action n m
  | .margin b => .margin (CodeMarginScale.enforce sc b)
  | .other auth ops => .other (LedgerScale.checked sc auth) ops

private theorem batch {l u : Ledger.State n} {ops : List (Op n)} {auth : Admit n}
    (safe : LedgerScale.Safe sc l) (hit : Ledger.run (LedgerScale.checked sc auth) l ops = some u) :
    LedgerScale.Safe sc u ∧ CodeMarginScale.Fits sc ops := by
  induction ops generalizing l with
  | nil => cases hit; exact ⟨safe,by simp [CodeMarginScale.Fits]⟩
  | cons op ops ih =>
    obtain ⟨w,settled,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,fits,mid⟩ := (LedgerScale.checked_step safe).mp settled
    obtain ⟨last,tail⟩ := ih mid more
    refine ⟨last,fun o h => ?_⟩
    rcases List.mem_cons.mp h with rfl | rest
    · exact fits
    · exact tail o rest

theorem checkedStep (cfg : valid c) (unit : c.tick = LedgerScale.tick sc c.asset)
    (sound : Sound c s) (safe : LedgerScale.Safe sc s.ledger)
    (held : Solvent c outside s) (hit : step c outside true s (enforce sc a) = some (t,e)) :
    Solvent c outside t ∧ Sound c t ∧ Owners s t ∧ LedgerScale.Safe sc t.ledger ∧
    CodeMarginScale.Fits sc e.ops := by
  obtain ⟨done,last⟩ := (accepts held).mp hit
  refine ⟨last,?_⟩
  cases a with
  | margin call =>
    obtain ⟨_,ran,pair⟩ := Option.map_eq_some_iff.mp done
    cases pair
    have policy := CodeMarginScale.enforced unit call
    obtain ⟨ok,_,owners⟩ := CodeMarginHistory.accounting (xs := [CodeMarginScale.enforce sc call])
      cfg sound (by simpa using policy)
    have fits := CodeMarginScale.safeStep unit safe policy
    simp only [CodeMarginHistory.run,CodeMarginHistory.commit,CodeMarginHistory.posted,ran,
      Option.isSome_some,ite_true,Option.getD_some] at ok owners fits
    exact ⟨ok,owners,fits⟩
  | other auth ops =>
    obtain ⟨l,ran,pair⟩ := Option.map_eq_some_iff.mp done
    cases pair
    obtain ⟨after,fits⟩ := batch safe ran
    refine ⟨⟨after.backed,sound.penalty,sound.positions,?_⟩,fun _ x h => ⟨x,h,rfl⟩,after,fits⟩
    have covers := last c.asset c.vault
    simp only [reserved,atVault,true_and,ite_true] at covers
    exact Nat.le_trans (Nat.le_add_right _ _) covers

theorem checkedRun (cfg : valid c) (unit : c.tick = LedgerScale.tick sc c.asset)
    (sound : Sound c s) (safe : LedgerScale.Safe sc s.ledger)
    (held : Solvent c outside s) (xs : List (Action n m)) :
    let result := run c outside true s (xs.map (enforce sc))
    Solvent c outside result.1 ∧ Sound c result.1 ∧ Owners s result.1 ∧
      LedgerScale.Safe sc result.1.ledger ∧
      ∀ e ∈ settled result.2, CodeMarginScale.Fits sc e.ops := by
  induction xs generalizing s with
  | nil => exact ⟨held,sound,fun _ x h => ⟨x,h,rfl⟩,safe,by simp [run,settled]⟩
  | cons a xs ih =>
    cases hit : step c outside true s (enforce sc a) with
    | none => simpa only [List.map_cons,rollback hit,settled,List.filterMap_cons,id_eq]
        using ih sound safe held
    | some p =>
      obtain ⟨u,e⟩ := p
      obtain ⟨bound,ok,owners,aligned,first⟩ := checkedStep cfg unit sound safe held hit
      obtain ⟨last,valid,later,precise,tail⟩ := ih ok aligned bound
      simp only [List.map_cons,run,hit,Option.map_some,Option.getD_some,settled,List.filterMap_cons,id_eq]
      refine ⟨last,valid,?_,precise,?_⟩
      · intro i x seen
        obtain ⟨y,found,same⟩ := owners i x seen
        obtain ⟨z,final,eq⟩ := later i y found
        exact ⟨z,final,eq.trans same⟩
      · intro f h
        rcases List.mem_cons.mp h with rfl | more
        · exact first
        · exact tail f more

end SoraSwap.CodeMarginReserve

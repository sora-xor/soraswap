/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentAdaptive

/-!
Transfers check registration and the source balance. They never require
matching recipient balances. Scope payers to custody and the callers
allowed to fund new IDs or deliver output. Use a separate condition on host admission.
-/
namespace SoraSwap.CodeIntentFunds
open CodeIntentSession (context within Same Scope masked)
open CodeIntentPrivacy (mask)
open CodeIntentCommit (proposal execute commit)
open CodeIntentPlan (plan)
open CodeIntentReceipt (effects)
open CodeIntentSelect (Registry input)
open CodeIntentPosting (post authorized)
open EscrowJournal (leg)
open CodePolicy (Loaded)
open Escrow (Config State)
open EscrowExecution (Context Call)
open Ledger (Op Asset Admit)

variable {n : Nat}

structure Balances (payer : Fin n → Prop) (l r : Ledger.State n) : Prop where
  registered : ∀ coin, l.policy coin = .absent ↔ r.policy coin = .absent
  funds : ∀ coin who, payer who → l.balance coin who = r.balance coin who

def allowed (payer : Fin n → Prop) (ctx : Context n) : Call n → Prop
  | .openIntent .. | .fill .. => payer ctx.actor
  | _ => True

def Charge (payer : Fin n → Prop) (o : List (Op n)) :=
  ∀ a ∈ o, ∃ coin src dst q, a = ⟨coin,.transfer src dst q⟩ ∧ payer src

variable {m : Registry} {payer : Fin n → Prop} {x : Loaded} {c : Config n} {s t : State n} {i : Nat}
  {grant other : Admit n} {ctx : Context n} {op : Call n} {b : Scope}

def charge (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) := (proposal file m c ctx s i op).map (·.ops)

theorem same_charge (ok : CodeIntentImage.Checked x) (same : Same b s t)
    (access : within b ctx i op) :
    charge x.file m c (context ctx grant) s i op = charge x.file m c (context ctx other) t i op := by
  have low := masked (m := m) (c := c) (grant := grant) (other := other) same access
  have eq := congrArg (fun f => f.bind fun w => effects (plan w)) low
  simp only [Option.bind_map,Function.comp_def,CodeIntentPrivacy.planned] at eq
  rw [charge,charge,CodeIntentCommit.proposed ok,CodeIntentCommit.proposed ok]
  simp only [authorized,context] at eq ⊢
  by_cases pass : ctx.assetOps = true ∧ c.custody ≠ c.fees
  · simpa [pass.1,pass.2,Option.map_bind,Function.comp_def,effects] using eq
  simp [pass]

private theorem one {src : Fin n} (funds : payer src) (coin : Asset) (dst : Fin n) (q : Nat) :
    Charge payer (leg coin src dst q) := by
  intro a hit
  unfold leg at hit
  split at hit
  · contradiction
  exact ⟨coin,src,dst,q,List.mem_singleton.mp hit,funds⟩

private theorem join {xs ys : List (Op n)} (a : Charge payer xs) (d : Charge payer ys) :
    Charge payer (xs ++ ys) :=
  fun o hit => (List.mem_append.mp hit).elim (a o) (d o)

theorem sources {ops : List (Op n)} (ok : CodeIntentImage.Checked x)
    (custody : payer c.custody) (funds : allowed payer ctx op)
    (yes : charge x.file m c (context ctx grant) s i op = some ops) : Charge payer ops := by
  obtain ⟨p,read,rfl⟩ := Option.map_eq_some_iff.mp yes
  rw [CodeIntentCommit.proposed ok] at read
  split at read
  case isFalse => contradiction
  obtain ⟨f,got,pre⟩ := Option.bind_eq_some_iff.mp read
  cases op <;> simp [input] at got
  all_goals subst f
  case openIntent a output q minimum bps deadline nonce =>
    simp [CodeIntentSelect.base,plan,CodeIntentPlan.create] at pre
    obtain ⟨_,rfl⟩ := pre
    intro coin hit
    exact ⟨a,ctx.actor,c.custody,q,List.mem_singleton.mp hit,funds⟩
  case fill =>
    simp [CodeIntentSelect.base,plan,CodeIntentPlan.fill,Option.bind_eq_some_iff] at pre
    obtain ⟨r,_,_,rfl⟩ := pre
    exact join (join (one (show payer ctx.actor from funds) _ _ _) (one custody _ _ _))
      (one custody _ _ _)
  case cancel =>
    simp [CodeIntentSelect.base,plan,CodeIntentPlan.cancel,Option.bind_eq_some_iff] at pre
    obtain ⟨r,_,_,rfl⟩ := pre
    exact one custody _ _ _

variable {l r u v : Ledger.State n}

theorem transfer {coin : Asset} {src dst : Fin n} {q : Nat}
    (same : Balances payer l r)
    (one : Ledger.step grant l ⟨coin,.transfer src dst q⟩ = some u)
    (two : Ledger.step other r ⟨coin,.transfer src dst q⟩ = some v) : Balances payer u v := by
  constructor
  · intro a
    by_cases equal : a = coin
    · subst a
      rw [Ledger.transfer_policy one,Ledger.transfer_policy two,same.registered]
    rw [(Ledger.frame one a equal).1,(Ledger.frame two a equal).1,same.registered]
  · intro a who permitted
    by_cases equal : a = coin
    · subst a
      have left := ((Ledger.exact_step one).2.1 who).2
      have right := ((Ledger.exact_step two).2.1 who).2
      rw [same.funds coin who permitted] at left
      exact Nat.add_right_cancel (left.trans right.symm)
    rw [(Ledger.frame one a equal).2.2,(Ledger.frame two a equal).2.2,same.funds a who permitted]

private theorem stable {coin : Asset} {src dst : Fin n} {q : Nat}
    (paid : Ledger.step grant l ⟨coin,.transfer src dst q⟩ = some u) :
    u.supply = l.supply := by
  funext a
  by_cases eq : a = coin
  · subst a
    exact (Ledger.exact_step paid).2.2
  exact (Ledger.frame paid a eq).2.1

/-- The second and third payments are checked against the ledger left by
their predecessors. Policies may observe payer balances at that point. -/
def Agreement (payer : Fin n → Prop) (l r : Ledger.State n) (grant other : Admit n) :=
  ∀ u v, Balances payer u v → u.supply = l.supply → v.supply = r.supply →
    ∀ coin src dst q, payer src →
      grant u ⟨coin,.transfer src dst q⟩ = other v ⟨coin,.transfer src dst q⟩

theorem parallel {ops : List (Op n)} (same : Balances payer l r)
    (auth : Agreement payer l r grant other) (proof : Charge payer ops) :
    (Ledger.run grant l ops).isSome = (Ledger.run other r ops).isSome ∧
      ∀ u v, Ledger.run grant l ops = some u → Ledger.run other r ops = some v →
        Balances payer u v := by
  induction ops generalizing l r with
  | nil =>
    refine ⟨rfl,?_⟩
    intro u v one two
    cases one
    cases two
    exact same
  | cons a ops ih =>
    obtain ⟨coin,src,dst,q,rfl,funds⟩ := proof a (by simp)
    have allowed := auth _ _ same rfl rfl coin src dst q funds
    have head : (Ledger.step grant l ⟨coin,.transfer src dst q⟩).isSome =
        (Ledger.step other r ⟨coin,.transfer src dst q⟩).isSome := by
      simp [Ledger.step,Ledger.allowed,allowed,same.registered coin,same.funds coin src funds]
      split <;> rfl
    rw [Ledger.run,Ledger.run]
    cases one : Ledger.step grant l ⟨coin,.transfer src dst q⟩ <;>
      cases two : Ledger.step other r ⟨coin,.transfer src dst q⟩ <;>
      rw [one,two] at head
    · simp
    · cases head
    · cases head
    · exact ih (transfer same one two)
        (fun u v balance left right =>
          auth u v balance (left.trans (stable one)) (right.trans (stable two)))
        (fun o hit => proof o (List.mem_cons_of_mem _ hit))

theorem consistent (ok : CodeIntentImage.Checked x)
    (records : Same b s t) (access : within b ctx i op)
    (custody : payer c.custody) (funds : allowed payer ctx op)
    (same : Balances payer s.ledger t.ledger)
    (auth : Agreement payer s.ledger t.ledger grant other) :
    (execute x.file m c (context ctx grant) s i op).isSome =
      (execute x.file m c (context ctx other) t i op).isSome ∧
    Balances payer (commit x.file m c (context ctx grant) s i op).ledger
      (commit x.file m c (context ctx other) t i op).ledger := by
  have eq := same_charge (m := m) (c := c) (grant := grant) (other := other) ok records access
  cases left : proposal x.file m c (context ctx grant) s i op <;>
    cases right : proposal x.file m c (context ctx other) t i op <;>
    simp only [charge,left,right,Option.map_some,Option.map_none,Option.some.injEq] at eq
  · simpa [commit,execute,left,right] using same
  · contradiction
  · contradiction
  rename_i p q
  have proof := sources (m := m) (ops := p.ops) (i := i) (s := s) (grant := grant) ok custody funds
    (by simp [charge,left])
  obtain ⟨bits,after⟩ := parallel same auth proof
  simp only [commit,execute,left,right,Option.bind_some,post,← eq]
  simp only [context]
  cases one : Ledger.run grant s.ledger p.ops <;> cases two : Ledger.run other t.ledger p.ops <;>
    simp only [one,two,Option.map_none,Option.map_some,Option.getD_some,Option.getD_none] at bits ⊢
  · exact ⟨True.intro,same⟩
  · cases bits
  · cases bits
  · exact ⟨rfl,after _ _ one two⟩

private theorem total {ops : List (Op n)} (proof : Charge payer ops)
    (paid : Ledger.run grant l ops = some u) : u.supply = l.supply := by
  induction ops generalizing l with
  | nil => cases paid; rfl
  | cons a ops ih =>
    obtain ⟨coin,src,dst,q,rfl,_⟩ := proof a (by simp)
    obtain ⟨v,head,tail⟩ := Option.bind_eq_some_iff.mp paid
    exact (ih (fun o h => proof o (List.mem_cons_of_mem _ h)) tail).trans (stable head)

theorem supply (ok : CodeIntentImage.Checked x) :
    (commit x.file m c (context ctx grant) s i op).ledger.supply = s.ledger.supply := by
  cases h : execute x.file m c (context ctx grant) s i op with
  | none => simp [commit,h]
  | some out =>
    simp only [commit,h,Option.map_some,Option.getD_some]
    obtain ⟨_,_,_,p,_,_,_,yes,ran,_⟩ := CodeIntentCommit.applied h
    have proved := sources (payer := fun _ => True) (ops := p.ops) (ctx := ctx) (c := c)
      (m := m) (i := i) (s := s) (grant := grant) (op := op) ok trivial (by cases op <;> trivial)
      (by simp [charge,yes])
    exact total proved ran

private theorem noDebit {ops : List (Op n)} {who : Fin n} (outside : ¬payer who)
    (proof : Charge payer ops) (coin : Asset) :
    Accounting.sumFor coin (Ledger.debit who) ops = 0 := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨currency,src,dst,q,rfl,member⟩ := proof a (by simp)
    have apart : who ≠ src := fun eq => outside (eq ▸ member)
    specialize ih (fun o hit => proof o (List.mem_cons_of_mem _ hit))
    simp [Accounting.sumFor,Ledger.debit,apart] at ih ⊢
    exact ih

/-- A nonpayer can be credited. The ledger never debits that account,
and a denied proposal leaves its balance unchanged, even if an earlier
leg paid that account tentatively. -/
theorem nonpayer (ok : CodeIntentImage.Checked x)
    (custody : payer c.custody) (funds : allowed payer ctx op)
    (coin : Asset) (who : Fin n) (outside : ¬payer who) :
    let active := context ctx grant
    let ops := (charge x.file m c active s i op).getD []
    (commit x.file m c active s i op).ledger.balance coin who = s.ledger.balance coin who +
      if (execute x.file m c active s i op).isSome then
        Accounting.sumFor coin (Ledger.credit who) ops else 0 := by
  dsimp only
  cases h : execute x.file m c (context ctx grant) s i op with
  | none => simp [commit,h]
  | some out =>
    obtain ⟨_,_,_,p,_,_,_,yes,ran,_⟩ := CodeIntentCommit.applied h
    have proof := sources (m := m) (ops := p.ops) (i := i) (s := s) (grant := grant) ok
      custody funds (by simp [charge,yes])
    have balance := (Accounting.exact_batch coin who ran).1
    rw [noDebit outside proof,Nat.add_zero] at balance
    simpa [commit,h,charge,yes] using balance

/-- Equal decisions on equal packets preserve every initial balance
difference. This covers recipients outside the payer set as well. -/
theorem offset (ok : CodeIntentImage.Checked x)
    (records : Same b s t) (access : within b ctx i op)
    (decision : (execute x.file m c (context ctx grant) s i op).isSome =
      (execute x.file m c (context ctx other) t i op).isSome)
    (coin : Asset) (who : Fin n) :
    (commit x.file m c (context ctx grant) s i op).ledger.balance coin who +
      t.ledger.balance coin who =
    (commit x.file m c (context ctx other) t i op).ledger.balance coin who +
      s.ledger.balance coin who := by
  cases first : execute x.file m c (context ctx grant) s i op <;>
    cases second : execute x.file m c (context ctx other) t i op <;>
      simp only [first,second,commit,Option.isSome_none,Option.isSome_some,Option.map_some,
        Option.map_none,Option.getD_some,Option.getD_none] at decision ⊢
  · exact Nat.add_comm _ _
  · contradiction
  · contradiction
  obtain ⟨_,_,_,p,_,_,_,a,left,_⟩ := CodeIntentCommit.applied first
  obtain ⟨_,_,_,q,_,_,_,d,right,_⟩ := CodeIntentCommit.applied second
  have eq := same_charge (m := m) (c := c) (grant := grant) (other := other) ok records access
  simp only [charge,a,d,Option.map_some,Option.some.injEq] at eq
  rw [← eq] at right
  have localLeft := (Accounting.exact_batch coin who left).1
  have localRight := (Accounting.exact_batch coin who right).1
  omega

end SoraSwap.CodeIntentFunds

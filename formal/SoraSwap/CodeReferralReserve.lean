/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralBatch

/-! Custody shared by independent registries for the same reward asset.
Other atomic ledger batches illustrate the precise condition needed of
an external admission policy. The extra guard is a model of that policy. -/
namespace SoraSwap.CodeReferralReserve
open CodePolicy (Loaded)
open ReferralExecution (Config Book Registry Rows Sound due initial)
open CodeReferralHistory (Attempt)
open CodeReferralSelect (unit)
open Accounting (sumFor)

variable {n m k : Nat}

structure Family (n k : Nat) where
  asset : Ledger.Asset
  treasury : Fin n
  digits : Option Nat
  config : Fin k → Config n

structure Coherent (f : Family n k) : Prop where
  valid : ∀ i, ReferralExecution.valid (f.config i)
  asset : ∀ i, (f.config i).asset = f.asset
  treasury : ∀ i, (f.config i).treasury = f.treasury
  ticks : ∀ i, (f.config i).tick = unit f.digits

structure World (n m k : Nat) where
  ledger : Ledger.State n
  books : Fin k → Book n m

def empty (l : Ledger.State n) (m k : Nat) : World n m k :=
  ⟨l,fun _ => (initial l m).book⟩

def total (w : World n m k) := ((List.finRange k).map fun i => due (w.books i)).sum

def Solvent (f : Family n k) (w : World n m k) : Prop :=
  total w ≤ w.ledger.balance f.asset f.treasury

instance (f : Family n k) (w : World n m k) : Decidable (Solvent f w) := by
  unfold Solvent; infer_instance

def free (f : Family n k) (w : World n m k) := w.ledger.balance f.asset f.treasury - total w

structure Safe (f : Family n k) (w : World n m k) : Prop where
  solvent : Solvent f w
  backed : Ledger.Backed w.ledger
  rows : ∀ i, Rows (f.config i) (w.books i)

inductive Action (n m k : Nat) where
  | call (index : Fin k) (a : Attempt n m)
  | other (auth : Ledger.Admit n) (ops : List (Ledger.Op n))

def current (w : World n m k) (i : Fin k) : Registry n m := ⟨w.ledger,w.books i⟩

def replace (w : World n m k) (i : Fin k) (s : Registry n m) : World n m k :=
  ⟨s.ledger,fun j => if j = i then s.book else w.books j⟩

def execute (file : CodeImage.File) (f : Family n k) (w : World n m k) :
    Action n m k → Option (World n m k)
  | .call i a =>
    (CodeReferralCommit.execute file f.digits (f.config i) (current w i) a).map (replace w i)
  | .other auth ops => (Ledger.run auth w.ledger ops).map fun l => {w with ledger := l}

def step (file : CodeImage.File) (f : Family n k) (w : World n m k) (a : Action n m k) := do
  let v ← execute file f w a
  match a with
  | .call .. => some v
  | .other .. => if Solvent f v then some v else none

def run (file : CodeImage.File) (f : Family n k) :
    World n m k → List (Action n m k) → World n m k × List Bool
  | w,[] => (w,[])
  | w,a :: xs =>
    let r := step file f w a
    let later := run file f (r.getD w) xs
    (later.1,r.isSome :: later.2)

variable {x : Loaded} {f : Family n k} {w v : World n m k} {i : Fin k}
  {a : Attempt n m} {l : Ledger.State n} {auth : Ledger.Admit n} {ops : List (Ledger.Op n)}

theorem zero (f : Family n k) (m : Nat) (backed : Ledger.Backed l) :
    Safe f (empty l m k) := by
  have nil : due (initial l m).book = 0 := by
    have no (xs : List (Fin m)) : (xs.map (fun _ => 0 : Fin m → Nat)).sum = 0 := by
      induction xs <;> simp_all
    exact no _
  have no (xs : List (Fin k)) : (xs.map fun _ => due (initial l m).book).sum = 0 := by
    induction xs <;> simp_all
  exact ⟨by simp [Solvent,total,empty,no],backed,
    fun j => (ReferralExecution.started (c := f.config j) m backed).rows⟩

theorem covered (safe : Safe f w) (i : Fin k) :
    due (w.books i) ≤ total w ∧ total w ≤ w.ledger.balance f.asset f.treasury := by
  refine ⟨?_,safe.solvent⟩
  have mem : due (w.books i) ∈ (List.finRange k).map (fun j => due (w.books j)) :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  obtain ⟨left,right,eq⟩ := List.append_of_mem mem
  rw [total,eq,List.sum_append,List.sum_cons]
  omega

theorem localSound (cfg : Coherent f) (safe : Safe f w) (i : Fin k) :
    Sound (f.config i) (w.ledger.balance f.asset f.treasury - due (w.books i)) (current w i) := by
  obtain ⟨one,two⟩ := covered safe i
  exact ⟨safe.rows i,safe.backed,by
    simp only [current,cfg.asset i,cfg.treasury i]
    omega⟩

theorem replaced (w : World n m k) (i : Fin k) (s : Registry n m) :
    total (replace w i s) + due (w.books i) = total w + due s.book := by
  have h := Ledger.sum_change (fun j => due ((replace w i s).books j)) (fun j => due (w.books j))
    i (by intro j h; simp [replace,h]) _ (List.nodup_finRange k) (List.mem_finRange i)
  simpa [total,replace] using h

theorem maintained (ok : CodeReferralImage.Checked x) (cfg : Coherent f) (safe : Safe f w)
    (hit : execute x.file f w (.call i a) = some v) :
    Safe f v ∧ free f v = free f w ∧ v.ledger.supply = w.ledger.supply ∧
      ∀ j, j ≠ i → v.books j = w.books j := by
  obtain ⟨s,ran,rfl⟩ := Option.map_eq_some_iff.mp hit
  have prior := localSound cfg safe i
  rw [CodeReferralCommit.posted ok (cfg.ticks i) prior.rows] at ran
  obtain ⟨sound,_,supply⟩ := ReferralExecution.preserves (cfg.valid i) prior
    (CodeReferralHistory.executed ran).2
  have cash := sound.custody
  rw [cfg.asset,cfg.treasury] at cash
  have delta := replaced w i s
  obtain ⟨one,two⟩ := covered safe i
  have eq : (replace w i s).ledger.balance f.asset f.treasury =
      free f w + total (replace w i s) := by
    change s.ledger.balance _ _ = _
    unfold free
    omega
  refine ⟨⟨by rw [Solvent,eq]; omega,sound.backed,?_⟩,?_,supply,?_⟩
  · intro j
    by_cases same : j = i
    · subst j; simpa [replace] using sound.rows
    · simpa [replace,same] using safe.rows j
  · unfold free
    rw [eq,Nat.add_sub_cancel]
    rfl
  · intro j away
    simp [replace,away]

def debits (f : Family n k) (ops : List (Ledger.Op n)) :=
  sumFor f.asset (Ledger.debit f.treasury) ops

def credits (f : Family n k) (ops : List (Ledger.Op n)) :=
  sumFor f.asset (Ledger.credit f.treasury) ops

theorem budget (safe : Safe f w) (hit : execute x.file f w (.other auth ops) = some v) :
    Solvent f v ↔ debits f ops ≤ free f w + credits f ops := by
  obtain ⟨out,ran,rfl⟩ := Option.map_eq_some_iff.mp hit
  have cash := (Accounting.exact_batch f.asset f.treasury ran).1
  have prior := safe.solvent
  change total w ≤ out.balance f.asset f.treasury ↔ _
  unfold Solvent at prior
  unfold debits credits free
  omega

theorem guarded (safe : Safe f w) (hit : execute x.file f w (.other auth ops) = some v) :
    step x.file f w (.other auth ops) =
      if debits f ops ≤ free f w + credits f ops then some v else none := by
  simp [step,hit,budget safe hit]

theorem admitted (ok : CodeReferralImage.Checked x) (cfg : Coherent f) (safe : Safe f w)
    {act : Action n m k} (hit : step x.file f w act = some v) :
    Safe f v ∧ execute x.file f w act = some v := by
  cases act with
  | call i a =>
    have done : execute x.file f w (.call i a) = some v := by simpa [step] using hit
    exact ⟨(maintained ok cfg safe done).1,done⟩
  | other auth ops =>
    obtain ⟨u,ran,yes⟩ := Option.bind_eq_some_iff.mp hit
    change (if Solvent f u then some u else none) = some v at yes
    split at yes
    · rename_i held
      cases yes
      refine ⟨?_,ran⟩
      obtain ⟨out,done,rfl⟩ := Option.map_eq_some_iff.mp ran
      have good := Ledger.batch_preserves auth ops safe.backed
      rw [Ledger.commit,done,Option.getD_some] at good
      exact ⟨held,good,safe.rows⟩
    · contradiction

theorem history (ok : CodeReferralImage.Checked x) (cfg : Coherent f) (safe : Safe f w)
    (xs : List (Action n m k)) :
    Safe f (run x.file f w xs).1 ∧ (run x.file f w xs).2.length = xs.length := by
  induction xs generalizing w with
  | nil => exact ⟨safe,rfl⟩
  | cons act xs ih =>
    have next : Safe f ((step x.file f w act).getD w) := by
      cases h : step x.file f w act with
      | none => exact safe
      | some u => exact (admitted ok cfg safe h).1
    exact ⟨(ih next).1,congrArg Nat.succ (ih next).2⟩

theorem started (ok : CodeReferralImage.Checked x) (cfg : Coherent f) (backed : Ledger.Backed l)
    (xs : List (Action n m k)) :
    Solvent f (run x.file f (empty l m k) xs).1 :=
  (history ok cfg (zero f m backed) xs).1.solvent

/-- A stricter implementation when intermediate balances can be observed.
Evaluate the additional admission check on the actual ledger before each
external operation. An incoming credit can fund a subsequent debit. -/
def protect (f : Family n k) (w : World n m k) (auth : Ledger.Admit n) : Ledger.Admit n :=
  fun s op => auth s op && decide (op.asset ≠ f.asset ∨
    total w + Ledger.debit f.treasury op.action ≤
      s.balance f.asset f.treasury + Ledger.credit f.treasury op.action)

theorem prefixBudget {s t : Ledger.State n} {op : Ledger.Op n}
    (prior : total w ≤ s.balance f.asset f.treasury)
    (hit : Ledger.step auth s op = some t) :
    Ledger.step (protect f w auth) s op = some t ↔ total w ≤ t.balance f.asset f.treasury := by
  have grant := (Ledger.exact_step hit).1
  have yes : Ledger.allowed s op.asset op.action = true := by
    have h := hit
    simp [Ledger.step] at h
    exact h.1.2
  have eq := ((Ledger.exact_step hit).2.1 f.treasury).2
  by_cases coin : f.asset = op.asset
  · rw [← coin] at eq
    simp only [Ledger.step,grant,yes,Bool.true_and,ite_true,Option.some.injEq] at hit
    rw [← coin] at yes
    simp [Ledger.step,protect,grant,yes,coin.symm,hit]
    omega
  · rw [(Ledger.frame hit f.asset coin).2.2]
    have h := Ne.symm coin
    simpa [Ledger.step,protect,grant,yes,h,prior] using hit

theorem protectedBatch {s t : Ledger.State n}
    (prior : total w ≤ s.balance f.asset f.treasury)
    (hit : Ledger.run (protect f w auth) s ops = some t) :
    Ledger.run auth s ops = some t ∧ total w ≤ t.balance f.asset f.treasury := by
  induction ops generalizing s with
  | nil => cases hit; exact ⟨rfl,prior⟩
  | cons op rest ih =>
    rw [Ledger.run] at hit ⊢
    obtain ⟨u,paid,tail⟩ := Option.bind_eq_some_iff.mp hit
    have raw : Ledger.step auth s op = some u := by
      have pass := (Ledger.exact_step paid).1
      have allow := (Bool.and_eq_true_iff.mp pass).1
      simpa only [Ledger.step,pass,allow,Bool.true_and] using paid
    obtain ⟨done,bound⟩ := ih ((prefixBudget prior raw).mp paid) tail
    rw [raw,Option.bind_some]
    exact ⟨done,bound⟩

theorem protectedExternal (safe : Safe f w)
    (hit : execute x.file f w (.other (protect f w auth) ops) = some v) :
    step x.file f w (.other auth ops) = some v ∧ Solvent f v := by
  obtain ⟨out,ran,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨original,solvent⟩ := protectedBatch safe.solvent ran
  have held : Solvent f {w with ledger := out} := solvent
  exact ⟨by simp [step,execute,original,held],held⟩

end SoraSwap.CodeReferralReserve

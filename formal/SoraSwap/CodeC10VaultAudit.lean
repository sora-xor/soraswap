/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10VaultBook
import SoraSwap.VaultAmounts

/-! Match a successful signed action to the old and new vault directory.
The first root is supplied separately. Every following root comes from
the preceding frame. Block heights are observations supplied by the host. -/
namespace SoraSwap.CodeC10VaultAudit
open VaultBatch (Registry Notice Ready Paid manager)
open CodeVaultDirectory (Directory project Later)
open CodeC10VaultBook (Names Bound)
open StatePoint (Store Proof commitment)
open StateRoot (Word)
open StateCell (Codec)
open PostedHistory (Policy Batch batch)
open MultiSigner (Call)

structure Evidence where
  height : Nat
  root : Word
  prior : List Proof
  after : List Proof

structure Frame where
  height : Nat
  db : Store
  prior : List Proof
  after : List Proof

def Frame.data (f : Frame) : Evidence :=
  ⟨f.height,commitment f.db,f.prior,f.after⟩

def Trust (db : Store) (f : Frame) :=
  CodeC10Cells.Trust db f.prior ∧ CodeC10Cells.Trust f.db f.after

def trusted (db : Store) : List Frame → Prop
  | [] => True
  | f :: fs => Trust db f ∧ trusted f.db fs

variable {n m v : Nat} {c : Registry n m v} {names : Names n v}
    {s t z : Directory n m v} {db : Store} {f : Frame} {d : Policy n}
    {x : Call n} {codec : Codec} {r : Notice n m v} {l : Ledger.State n}

def inspect (names : Names n v) (c : Registry n m v) (s : Directory n m v)
    (codec : Codec) (d : Policy n) (b : Batch n) (root : Word) (e : Evidence) :=
  (VaultBatch.one c s d b e.height).filter fun (t,_) =>
    CodeC10VaultBook.check codec names c s d root e.prior &&
    CodeC10VaultBook.check codec names c t d e.root e.after

def Opened (codec : Codec) (names : Names n v) (c : Registry n m v) (s : Directory n m v)
    (d : Policy n) (db : Store) (ps : List Proof) :=
  Bound codec names c s d db ∧ ps.map Proof.path =
      CodeC10Cells.paths codec c.address (CodeC10VaultBook.claims names c s) ∧
    (ps.map Proof.path).Nodup ∧ StateJournal.verified (commitment db) ps = true

structure Entry (names : Names n v) (c : Registry n m v) (s t : Directory n m v)
    (db : Store) (f : Frame) (codec : Codec) (d : Policy n)
    (x : Call n) (r : Notice n m v) : Prop where
  computed : VaultBatch.one c s d (batch x) f.height = some (t,r)
  time : r.height = f.height
  paid : Paid c s t d x r
  before : Opened codec names c s d db f.prior
  after : Opened codec names c t d f.db f.after
  economics : VaultAmounts.Amounts (manager c r.vault r.height)
    (project s r.vault) (project t r.vault) r.actor r.op r.event
  principal : x.inv.ops = VaultJournal.postings (c.cfg r.vault)
    (VaultAmounts.event (project s r.vault) r.actor r.op)

theorem accepted (ready : Ready c s) (trust : Trust db f)
    (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some l)
    (ok : inspect names c s codec d (batch x) (commitment db) f.data = some (t,r)) :
    Entry names c s t db f codec d x r ∧ t.ledger = l := by
  simp only [inspect,Frame.data,Option.filter_eq_some_iff,Bool.and_eq_true] at ok
  obtain ⟨run,first,last⟩ := ok
  obtain ⟨paid,same,height⟩ := VaultBatch.accepted ready ran run
  obtain ⟨_,_,_,app⟩ := paid.assigned
  have old : VaultPosted.Ready (manager c r.vault r.height) (project s r.vault) :=
    ⟨ready.2 _,by intro j; simp [manager]⟩
  exact ⟨⟨run,height,paid,CodeC10VaultBook.authenticated ready trust.1 first,
    CodeC10VaultBook.authenticated paid.after trust.2 last,
    VaultAmounts.amounts old app,VaultAmounts.payments old app⟩,same⟩

theorem request {i : Fin m} {q : Nat}
    (a : Entry names c s t db f codec d x r) (op : r.op = .request i q) :
    let due := f.height + (s.totals r.vault).delay
    s.rows i = none ∧ t.rows i = some (r.vault,⟨r.actor,q,due⟩) ∧
    t.status i = .waiting ∧ t.index.next = s.index.next + 1 ∧
    t.index.byIndex s.index.next = some i ∧
    x.inv.ops = [⟨(c.cfg r.vault).share,.burn r.actor q⟩] ∧
    (∀ u, Later c.cfg t u →
      u.rows i = some (r.vault,⟨r.actor,q,due⟩) ∧ u.index.byIndex s.index.next = some i) := by
  have run := a.paid.run
  rw [op] at run
  have vacant := (CodeVaultDirectory.correspondence.mp run).1
  have fresh : s.rows i = none := Option.isNone_iff_eq_none.mp vacant
  have effect := a.economics.effect
  rw [op,VaultAmounts.Effect] at effect
  have written := CodeVaultDirectory.located.mp effect.2.2.1
  change t.rows i = some (r.vault,⟨r.actor,q,t.slot + (s.totals r.vault).delay⟩) at written
  rw [a.paid.height.2,a.time] at written
  have waiting := effect.2.2.2.1
  simp [project,CodeVaultDirectory.binding,written] at waiting
  have event := a.economics.payment
  rw [op,VaultAmounts.event] at event
  have index := a.paid.index
  rw [event,CodeVaultIndex.update] at index
  have attached : t.index.byIndex s.index.next = some i := by
    simp [index,CodeVaultIndex.append]
  refine ⟨fresh,written,waiting,by rw [index]; rfl,attached,?_,?_⟩
  · rw [a.paid.exactOps,event]; rfl
  · intro u later
    obtain ⟨_,saved,row,_⟩ := later.saved a.paid.after.1 written attached
    exact ⟨row,saved⟩

theorem claim {i : Fin m} (a : Entry names c s t db f codec d x r) (op : r.op = .claim i) :
    ∃ q due, 0 < q ∧ due ≤ f.height ∧ s.rows i = some (r.vault,⟨r.actor,q,due⟩) ∧
    t.rows i = s.rows i ∧ s.status i ≠ .paid ∧ t.status i = .paid ∧
    t.index = s.index ∧ (t.totals r.vault).pending + q = (s.totals r.vault).pending ∧
    x.inv.ops = [⟨(c.cfg r.vault).underlying,.transfer (c.cfg r.vault).custody r.actor q⟩] ∧
    ∀ u, Later c.cfg t u → ∀ grant j who amount,
      CodeVaultDirectory.execute c.cfg grant u j who (.claim i) = none ∧
      CodeVaultDirectory.execute c.cfg grant u j who (.request i amount) = none := by
  have run := a.paid.run
  rw [op] at run
  obtain ⟨saved,old,stored,_,_,paid⟩ := CodeVaultDirectory.settled run
  change s.rows i = some (r.vault,saved) at old
  have effect := a.economics.effect
  have pos := a.economics.positive
  rw [op,VaultAmounts.Effect] at effect
  rw [op,VaultAmounts.amount] at pos
  obtain ⟨due,le,present⟩ := effect.1
  change due ≤ t.slot at le
  rw [a.paid.height.2,a.time] at le
  have row := CodeVaultDirectory.located.mp present
  have unpaid := effect.2.1
  simp [project,CodeVaultDirectory.binding,old] at unpaid
  have event := a.economics.payment
  rw [op,VaultAmounts.event] at event
  exact ⟨_,due,pos,le,row,stored.trans old.symm,unpaid,paid,
    by rw [a.paid.index,event]; rfl,effect.2.2.2.2.2.2.1,
    by rw [a.paid.exactOps,event]; rfl,fun _ later => a.paid.final op later⟩

end SoraSwap.CodeC10VaultAudit

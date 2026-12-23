/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveOpening

/-!
A local, optional check on a journal position. Choose the program by
the captured writer, take all four payment operands from the row and
recover whole units by exact division for perps. The margin market
and the opening and prefix for the store remain explicit inputs.
-/
namespace SoraSwap.CodeC10MoveEvidence
open CodeMoveSpec
open CodeC10Policy (Loaded)
open CodeC10Moves (Bundle dispatch run)
open CodeMoveJournal (recorded recover)
open CodeC10MoveJournal (Replay Image row key)
open CodeC10MoveOpening (typed check verify)
open CodeMoveStorage (Snapshot host)
open CodeMoveOpening (keys staged journal)
open StatePoint (commitment Proof Store)
open Ledger (Op State Admit)
open CodeC10Events (Event Valid)

variable {n i : Nat} {α : Type} {files : List Loaded} {e : Event α String}
  {env : SourceBatch.Inputs n} {t : AssetIntent.Ticket} {b : AssetBinding.Binding}
  {site : AssetPath.Site} {o : Op n} {auth : Admit n} {u v : State n} {k : Kind}

def identify (name : String) := kinds.find? fun j => j.name == name

theorem identified (k : Kind) : identify k.name = some k := by
  cases k <;> decide +kernel

def build (name market : String) (o : Op n) : Option (Call n) := do
  let k ← identify name
  let .transfer src dst q := o.action | none
  return ⟨k,src,dst,o.asset,q,market,Int.ofNat (q / 10^28)⟩

structure Data where
  market : String
  state : Snapshot
  root : StateRoot.Word
  prior : List StateJournal.Event
  points : List Proof

def openRow (files : List Loaded) (name : String) (o : Op n) (d : Data) : Option (Call n) := do
  let c ← build name d.market o
  guard (check files d.state c d.root d.prior d.points)
  return c

def Realizes (files : List Loaded) (d : Data) (c : Call n) (db : Store) (auth : Admit n)
    (o : Op n) (u v : State n) :=
  let s := typed (staged d.state db d.prior)
  let h := host s
  StateJournal.Valid (StatePoint.read db) (journal d.state d.prior c) ∧
  (d.points.map Proof.path).Nodup ∧
  (∀ p, p ∈ d.points.map Proof.path ↔ p ∈ StateJournal.needed (journal d.state d.prior c)) ∧
  CodeMoveSnapshot.Supports s c ∧
  (CodeC10MovePrivacy.observe files h c).map CodeC10MoveOpening.lookups =
    some ((keys c).map CodeC10MoveOpening.query) ∧
  dispatch files h c = some [o] ∧ run files auth h u [c] = some v

theorem realizes (ok : Bundle files) {d : Data} {db : Store} {c : Call n}
    (fit : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db d.points)
    (root : d.root = commitment db)
    (pass : check files d.state c d.root d.prior d.points = true)
    (paid : Ledger.step auth u (recorded c) = some v) :
    Realizes files d c db auth (recorded c) u v := by
  rw [root] at pass
  obtain ⟨bound,valid,distinct,required⟩ := CodeC10MoveOpening.bound ok fit safe pass
  obtain ⟨_,order,sent⟩ := CodeC10MoveOpening.traced ok fit safe pass
  refine ⟨valid,distinct,required,((CodeC10MoveOpening.exact_check ok).mp bound).2,
    order,sent,?_⟩
  simp [run,CodeC10Moves.collect,sent,Ledger.run,paid]

def Opened (files : List Loaded) (env : SourceBatch.Inputs n) (t : AssetIntent.Ticket) (i : Nat)
    (b : AssetBinding.Binding) (o : Op n) (auth : Admit n) (u v : State n)
    (name : String) (k : Kind) :=
  ∀ d : Data, ∃ c,
    build name d.market o = some c ∧
    (∀ f, recover (CodeScoped.isolate env t f) t i b k d.market c.whole = some c) ∧
    c.kind = k ∧ c.market = d.market ∧ recorded c = o ∧ 0 < c.quantity ∧
    openRow files name o d =
      (if check files d.state c d.root d.prior d.points then some c else none) ∧
    (openRow files name o d = some c →
      (k = .perps → 0 < c.whole ∧ c.quantity = c.whole.toNat * 10^28) ∧
      ∀ db, StatePoint.size db < 2^64 → ¬ StateJournal.ConflictAt db d.points →
        d.root = commitment db → Realizes files d c db auth o u v)

theorem opened (ok : Bundle files) (rep : Replay files env t i b o auth u v k)
    (paid : Ledger.step auth u o = some v) :
    Opened files env t i b o auth u v k.name k := by
  intro d
  let q := match o.action with | .transfer _ _ q => q | _ => 0
  obtain ⟨c,same,kind,market,whole,record,pos,_⟩ := rep.cases d.market (Int.ofNat (q / 10^28))
  have eq : c.whole = Int.ofNat (c.quantity / 10^28) := by rw [whole]; simp [q,← record,recorded]
  have built : build k.name d.market o = some c := by
    rw [← record]
    rw [build,identified,← kind,← market]
    change some {c with whole := Int.ofNat (c.quantity / 10^28)} = _
    rw [← eq]
  have checked : openRow files k.name o d =
      (if check files d.state c d.root d.prior d.points then some c else none) := by
    simp [openRow,built,guard]
    split <;> rfl
  refine ⟨c,built,by rw [whole]; exact same,kind,market,record,pos,checked,?_⟩
  intro pass
  rw [checked] at pass
  split at pass
  · rename_i yes
    refine ⟨fun perps => ?_,fun db fit safe root => ?_⟩
    · obtain ⟨big,_,scale,_⟩ := CodeC10MoveOpening.converted ok
        (Bool.and_eq_true_iff.mp yes).1 (kind.trans perps)
      exact ⟨big,scale⟩
    · rw [← record] at paid ⊢
      exact realizes ok fit safe root yes paid
  · contradiction

end SoraSwap.CodeC10MoveEvidence

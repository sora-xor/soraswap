/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedHistory

/-! Recover exact executor accumulation over every accepted sequence,
including histories starting from nonzero counters. Count batches,
not journal rows. Denied attempts contribute no posted batch. -/
namespace SoraSwap.CodeSeedAccounting
open SeedPosted (Manager State Mint)
open CodePolicy (Loaded)
open PostedHistory (Batch Policy scan)
open CodeSeedCommit (extract lines)
open CodeSeedRuntime (execute receipt)
open CodeImage (File)

variable {n : Nat}

structure Credit where
  base : Nat
  quote : Nat
  shares : Nat
  height : Nat

structure Item (file : File) (d : Policy n) (c : Manager n) (s : State n)
    (b : Batch n) (v : State n) (k : Credit) : Prop where
  step : CodeSeedHistory.step file d c s b = some v
  time : s.slot ≤ k.height ∧ k.height = v.slot
  funded : ∃ actor i a m, extract c s actor k.height i = some a ∧
    k = ⟨a.base,a.quote,m.minted,v.slot⟩ ∧ lines c a = b.ops ∧
    Mint c s v k.base k.quote m ∧
    execute file c s c.factory.account k.height a.base a.quote a.left a.right (fun _ _ => true) =
      some (receipt c s k.height a.base a.quote m,v.ledger)

inductive Record (file : File) (d : Policy n) (c : Manager n) :
    State n → List (Batch n) → State n → List Credit → Prop
  | empty (s) : Record file d c s [] s []
  | add {s b v k bs z ks} (item : Item file d c s b v k)
      (rest : Record file d c v bs z ks) : Record file d c s (b::bs) z (k::ks)

structure Sum (s z : State n) (bs : List (Batch n)) (ks : List Credit) : Prop where
  length : ks.length = bs.length
  count : z.totals.count = s.totals.count + bs.length
  base : z.totals.base = s.totals.base + (ks.map Credit.base).sum
  quote : z.totals.quote = s.totals.quote + (ks.map Credit.quote).sum
  shares : z.totals.shares = s.totals.shares + (ks.map Credit.shares).sum
  position : z.base.current.shares = s.base.current.shares + (ks.map Credit.shares).sum
  issued : z.base.total = s.base.total + (ks.map Credit.shares).sum
  slots : s.slot ≤ z.slot
  positive : ∀ k ∈ ks, 0 < k.base ∧ 0 < k.quote ∧ 0 < k.shares ∧ s.slot ≤ k.height ∧ k.height ≤ z.slot

variable {x : Loaded} {file : File} {d : Policy n} {c : Manager n} {s v z : State n}
    {b : Batch n} {bs : List (Batch n)} {ks : List Credit}

theorem single (h : CodeSeedImage.Checked x)
    (ran : CodeSeedHistory.step x.file d c s b = some v) :
    ∃ k, Item x.file d c s b v k := by
  have ok := ran
  rw [CodeSeedHistory.simulate h,SeedPosted.step] at ok
  obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨⟨next,ops⟩,chosen⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i checks
  obtain ⟨_,_,_,binding,time,eq,_⟩ := checks
  obtain ⟨l,paid,after⟩ := Option.bind_eq_some_iff.mp rest
  cases after
  obtain ⟨call,m,p⟩ := CodeSeedCommit.witness chosen
  have same : (next l).ledger = l := by cases chosen <;> rfl
  have journal : lines c call = b.ops := p.ordered.trans eq.symm
  refine ⟨⟨call.base,call.quote,m.minted,c.now a.ticket⟩,ran,⟨time,(p.slot l).symm⟩,
    actor,i,call,m,p.input,?_,journal,p.minted l,?_⟩
  · rw [p.slot]
  · rw [CodeSeedRuntime.executed h binding p.accepted,ite_eq_left ⟨rfl,p.base,p.quote⟩]
    rw [← journal] at paid
    unfold lines at paid
    rw [paid,Option.map_some,same]

theorem sum (proof : Record file d c s bs z ks) : Sum s z bs ks := by
  induction proof with
  | empty => constructor <;> simp
  | @add s b v k bs z ks item _ totals =>
    obtain ⟨actor,i,a,m,_,values,_,mint,_⟩ := item.funded
    have pos := mint.terms.positive
    have shares : k.shares = m.minted := congrArg Credit.shares values
    obtain ⟨size,count,base,quote,issued,position,supply,clock,positive⟩ := totals
    have advance := Nat.le_trans item.time.1 (Nat.le_of_eq item.time.2)
    refine ⟨by simp [size],?_,?_,?_,?_,?_,?_,Nat.le_trans advance clock,?_⟩
    · simp [count,mint.counters,SeedPosted.counters,Nat.add_assoc,Nat.add_comm 1]
    · simp [base,mint.counters,SeedPosted.counters,SeedPosted.order,Nat.add_assoc]
    · simp [quote,mint.counters,SeedPosted.counters,SeedPosted.order,Nat.add_assoc]
    · simp [issued,mint.counters,SeedPosted.counters,shares,Nat.add_assoc]
    · simp [position,mint.position,shares,Nat.add_assoc]
    · simp [supply,mint.issued,shares,Nat.add_assoc]
    · intro t mem
      rcases List.mem_cons.mp mem with rfl|hit
      · exact ⟨mint.base,mint.quote,shares.symm ▸ pos,item.time.1,Nat.le_trans (Nat.le_of_eq item.time.2) clock⟩
      · obtain ⟨x,y,p,before,after⟩ := positive t hit
        exact ⟨x,y,p,Nat.le_trans advance before,after⟩

theorem recorded (h : CodeSeedImage.Checked x)
    (checked : scan (CodeSeedHistory.step x.file d c) s bs = some z) :
    ∃ ks, Record x.file d c s bs z ks ∧ Sum s z bs ks := by
  suffices ∃ ks, Record x.file d c s bs z ks by
    obtain ⟨ks,rows⟩ := this
    exact ⟨ks,rows,sum rows⟩
  induction bs generalizing s with
  | nil =>
    simp [scan] at checked
    subst z
    exact ⟨[],.empty _⟩
  | cons b bs ih =>
    obtain ⟨v,one,later⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨k,item⟩ := single h one
    obtain ⟨ks,rows⟩ := ih later
    exact ⟨k::ks,.add item rows⟩

theorem count (h : CodeSeedImage.Checked x)
    (checked : scan (CodeSeedHistory.step x.file d c) s bs = some z) :
    z.totals.count = s.totals.count + bs.length := by
  obtain ⟨_,_,totals⟩ := recorded h checked
  exact totals.count

end SoraSwap.CodeSeedAccounting

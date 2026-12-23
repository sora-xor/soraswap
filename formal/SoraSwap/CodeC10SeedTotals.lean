/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedRelease
import SoraSwap.CodeC10SeedDisclosure

/-! Recover the positive credits from the C10 batch checker. The closing
store is derived by applying the receipts in order, starting from the
opening snapshot. An observer needs no knowledge of the signed request
or of any intermediate view to obtain the interval totals. -/
namespace SoraSwap.CodeC10SeedTotals
open SeedPosted (Manager State Mint Ready)
open PostedHistory (Batch Policy scan posted)
open CodeSeedCommit (extract lines)
open CodeSeedRuntime (receipt)
open CodeSeedAccounting (Credit Sum)
open CodeC10SeedLedger (execute step)
open CodeC10SeedRelease (Verified checkedHistory)
open CodeSeedGate (Consistent applyOutput)
open CodeSeedAdmin (Store)
open CodeImage (File Root)

variable {n : Nat}

structure Item (file : File) (d : Policy n) (c : Manager n) (s : State n)
    (b : Batch n) (v : State n) (k : Credit) : Prop where
  step : CodeC10SeedLedger.step file d c s b = some v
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

variable {file : File} {d : Policy n} {c : Manager n} {s v z : State n}
    {b : Batch n} {bs : List (Batch n)} {ks : List Credit}

theorem single (h : CodeC10SeedProgram.check file = true)
    (ran : CodeC10SeedLedger.step file d c s b = some v) :
    ∃ k, Item file d c s b v k := by
  have ok := ran
  rw [CodeC10SeedLedger.simulate h,SeedPosted.step] at ok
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
  · rw [CodeC10SeedLedger.executed h binding p.accepted,ite_eq_left ⟨rfl,p.base,p.quote⟩]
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

theorem recorded (h : CodeC10SeedProgram.check file = true)
    (checked : scan (CodeC10SeedLedger.step file d c) s bs = some z) :
    ∃ ks, Record file d c s bs z ks ∧ Sum s z bs ks := by
  suffices ∃ ks, Record file d c s bs z ks by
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

def update (store : Store n) (k : Credit) : Store n :=
  {store with totals := ⟨store.totals.count + 1,store.totals.base + k.base,
    store.totals.quote + k.quote,store.totals.shares + k.shares⟩,slot := k.height}

theorem written {a : Store n} (initial : Consistent c s a)
    (records : Record file d c s bs z ks) :
    Consistent c z (ks.foldl update a) := by
  induction records generalizing a with
  | empty => exact initial
  | @add s b v k bs z ks item rest ih =>
    rw [List.foldl_cons]
    apply ih
    obtain ⟨actor,i,call,m,_,values,_,mint,_⟩ := item.funded
    have h := (CodeSeedGate.written initial mint).1
    have totals := initial.2.2.2.2.2.2.1
    have shares : k.shares = m.minted := congrArg Credit.shares values
    have clock := item.time.2
    have same : update a k = applyOutput a (receipt c s v.slot k.base k.quote m) := by
      simp [update,applyOutput,receipt,totals,clock,shares,SeedPosted.counters,SeedPosted.order]
    exact same.symm ▸ h

theorem window {p : SignerTimeline.Population} {xs : List (MultiSigner.Step p n)}
    {pool : File} {entries : List AssetAccess.Entry} {roots : List Root}
    (image : Verified file pool entries roots) (ready : Ready c s)
    (ok : scan (step file d c) s (posted s.ledger xs) = some z)
    (a : Store n) (consistent : Consistent c s a) :
    z.ledger.supply = s.ledger.supply ∧
    (∀ asset, z.ledger.balance asset c.executor = s.ledger.balance asset c.executor) ∧
    ∃ credits, Record file d c s (posted s.ledger xs) z credits ∧
      Sum s z (posted s.ledger xs) credits ∧
      Consistent c z (credits.foldl update a) ∧
      ∀ subject observer, CodeC10SeedDisclosure.compare file a (credits.foldl update a) subject observer =
        some ⟨credits.length,(credits.map Credit.base).sum,(credits.map Credit.quote).sum,
          (credits.map Credit.shares).sum,z.slot⟩ := by
  have closed := (checkedHistory image ready ok).closing.history
  obtain ⟨credits,records,totals⟩ := recorded image.program ok
  have final := written consistent records
  refine ⟨closed.supply,closed.executor,credits,records,totals,final,fun first last => ?_⟩
  rw [totals.length]
  exact CodeC10SeedDisclosure.interval image.program first last consistent final totals

end SoraSwap.CodeC10SeedTotals

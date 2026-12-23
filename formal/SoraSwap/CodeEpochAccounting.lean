/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochMove
import SoraSwap.CodeEpochImage

/-! Couple the emitted auction packets to the admitted ledger transition.
A rejected helper or a failed debit returns the original ledger under
atomic commit, including after an earlier successful payment. -/
namespace SoraSwap.CodeEpochAccounting
open CodeEpochMachine (Host)
open CodeEpochBlocks (load known fetched)
open CodeEpochMove (Answers inspect checked)
open CodeC10Policy (Loaded)
open CodeC10Image (text raw)
open Ledger (State Admit Asset Op Backed run step commit)
open AuctionSettlement (Paid)
open AuctionSettlement.Projection (leg)

variable {n : Nat} {x : Loaded} {src dst : Fin n} {q : Nat} {coin : Asset}
  {h : Host} {auth : Admit n} {s t : State n}

theorem site (ok : CodeEpochImage.Checked x) :
    2895 < (text x.file).size ∧ raw x.file 2895 = 0x6000002c ∧
    CodeC10Word.decode (raw x.file 2895) = some (.syscall 0x2c) ∧
    CodeEpochBlocks.sites (load x.file) = [(2895,CodePolicy.number .transfer)] := by
  have row := CodeEpochBlocks.inventory.2.2
  rw [← ok.code] at row
  obtain ⟨live,hit⟩ := fetched x.file 2895 _ row.2
  have word : raw x.file 2895 = 0x6000002c := by rw [raw,← CodeImage.fetch_eq,hit]
  exact ⟨Nat.lt_of_lt_of_le live ok.bound,word,by rw [word]; decide +kernel,row.1⟩

def execute (file : CodeImage.File) (host : Host) (auth : Admit n) (s : State n)
    (src dst : Fin n) (coin : Asset) (q : Nat) :=
  (inspect (load file) host src dst coin q).bind (run auth s)

theorem response (ok : CodeEpochImage.Checked x) (answers : Answers h src dst q) :
    execute x.file h auth s src dst coin q =
      if 0 < q then
        if src = dst then none else step auth s ⟨coin,.transfer src dst q⟩
      else some s := by
  rw [execute,checked ok.code answers]
  by_cases pos : 0 < q <;> by_cases same : src = dst <;>
    simp [leg,run,pos,same]

structure Effects (auth : Admit n) (s t : State n) (src dst : Fin n) (coin : Asset) (q : Nat) : Prop where
  exact : Paid s t src dst coin q
  limited : q ≤ s.balance coin src
  granted : 0 < q → src ≠ dst ∧ auth s ⟨coin,.transfer src dst q⟩ = true
  other : ∀ a, a ≠ coin → t.balance a = s.balance a
  supply : t.supply = s.supply
  policy : t.policy = s.policy

theorem effects (ok : CodeEpochImage.Checked x) (answers : Answers h src dst q)
    (ran : execute x.file h auth s src dst coin q = some t) :
    Effects auth s t src dst coin q := by
  rw [response ok answers] at ran
  split at ran
  · split at ran
    · contradiction
    rename_i distinct
    obtain ⟨permission,balances,supply⟩ := Ledger.exact_step ran
    have fromSrc := balances src
    have toDst := balances dst
    simp [Ledger.debit,Ledger.credit,distinct,Ne.symm distinct] at fromSrc toDst
    refine ⟨⟨fromSrc.2,toDst,?_⟩,fromSrc.1,fun _ => ⟨distinct,permission⟩,
      fun a ne => (Ledger.frame ran a ne).2.2,?_,?_⟩
    · intro i left right
      simpa [Ledger.debit,Ledger.credit,left,right] using (balances i).2
    · funext a
      by_cases same : a = coin
      · subst a
        simpa [Ledger.issued,Ledger.destroyed] using supply
      · exact (Ledger.frame ran a same).2.1
    · funext a
      by_cases same : a = coin
      · subst a
        exact Ledger.transfer_policy ran
      · exact (Ledger.frame ran a same).1
  · have : q = 0 := by omega
    cases Option.some.inj ran
    subst q
    exact ⟨by simp [Paid],Nat.zero_le _,by simp,by simp,rfl,rfl⟩

theorem conserved (ok : CodeEpochImage.Checked x) (answers : Answers h src dst q)
    (funded : Backed s) :
    Backed ((execute x.file h auth s src dst coin q).getD s) := by
  unfold execute
  rw [checked ok.code answers]
  split
  · exact funded
  · exact Ledger.batch_preserves _ _ funded

variable {g : Host} {a b u v : Nat}

/-- In the settlement order, proceeds precede the refund. Either leg can be zero. -/
def both (file : CodeImage.File) (h g : Host) (auth : Admit n) (s : State n) (src dst : Fin n)
    (a b u v : Nat) : Option (State n) := do
  let first ← inspect (load file) h src dst a u
  let second ← inspect (load file) g src dst b v
  run auth s (first ++ second)

theorem ordered (ok : CodeEpochImage.Checked x) (first : Answers h src dst u)
    (second : Answers g src dst v) (distinct : src ≠ dst) :
    both x.file h g auth s src dst a b u v =
      run auth s (leg src dst a u ++ leg src dst b v) := by
  simp [both,checked ok.code first,checked ok.code second,distinct]

theorem settlement (ok : CodeEpochImage.Checked x) (first : Answers h src dst u)
    (second : Answers g src dst v) (distinct : src ≠ dst) (different : a ≠ b)
    (ran : both x.file h g auth s src dst a b u v = some t) :
    Paid s t src dst a u ∧ Paid s t src dst b v ∧ AuctionSettlement.Frame s t a b := by
  rw [ordered ok first second distinct] at ran
  exact AuctionSettlement.legs distinct different ran

theorem refundFailure (ok : CodeEpochImage.Checked x) (first : Answers h src dst u)
    (second : Answers g src dst v) (distinct : src ≠ dst)
    (before : run auth s (leg src dst a u) = some t) (positive : 0 < v)
    (fail : step auth t ⟨b,.transfer src dst v⟩ = none) :
    (both x.file h g auth s src dst a b u v).getD s = s := by
  have paid : leg src dst b v = [⟨b,.transfer src dst v⟩] := by simp [leg,positive]
  rw [ordered ok first second distinct,paid]
  exact Ledger.rollback (after := []) before fail

end SoraSwap.CodeEpochAccounting

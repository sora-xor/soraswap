/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Activation
import SoraSwap.CodeSale

/-!
The two supply-changing sites in create_token_sale. A symbolic path to
the mint setup must have passed the registration, with the same asset
parameter. Each successful call to the host still assumes the stated ABI.
-/
namespace SoraSwap.CodeC10Issue
open CodeSale (owner method parameter)
open CodeSaleWords (Field index)
open CodeCatalog (Card)
open CodeC10Catalog (book)
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeValues (Tree get)
open CodeFacts (Bank bank)
open CodeC10Values (Run next)
open CodeRecipes (Job)

def registration : Card :=
  ⟨owner,method,0,4100,.register,0,[("sale_asset",.reg 9),("owning_domain",.reg 23)]⟩

def issuance : Card :=
  ⟨owner,method,1,4119,.mint,9,
    [("FactoryAccount",.state 25 26),("sale_asset",.reg 9),("initial_supply",.reg 6)]⟩

def job : Job :=
  ⟨owner,method,3995,240,
   [⟨"sale",.name⟩,parameter .domain,parameter .asset,⟨"payment_asset",.asset⟩,
    ⟨"treasury",.account⟩,parameter .supply,⟨"claim_inventory",.quantity⟩,
    ⟨"seed_inventory",.quantity⟩,⟨"unit_price",.decimal⟩,⟨"soft_cap",.quantity⟩,
    ⟨"hard_cap",.quantity⟩,⟨"claim_start_slot",.integer⟩,⟨"claim_end_slot",.integer⟩],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem catalog :
    registration ∈ book ∧ issuance ∈ book ∧
    CodeC10Origin.start registration = 4087 ∧ CodeC10Origin.start issuance = 4101 ∧
    CodeC10Recipes.signatures job = true ∧
    ([Field.domain,.asset,.supply].all fun k =>
      decide (job.params[index k]? = some (parameter k))) = true ∧
    ((AssetBinding.get AssetBindings.all (owner ++ "." ++ method)).any fun f =>
      decide (f.params = job.params.map AssetABI.Param.key ∧
        f.writes = [registration.write,issuance.write])) = true := by
  decide +kernel

def previous (f : File) (i : Nat) (fs : CodeFacts.Facts) :=
  (next f i (bank fs)).all fun j => decide (4087 < j → j ≤ 4101 → i+1 = j)

def param (t : Tree) (i r n : Nat) :=
  decide ((get t i).bind (fun fs => bank fs (.reg r)) = some (.param n))

def check (x : Loaded) (t : Tree) (p : CodeRanks.Plan) (path : List Nat) :=
  x.file.owner == owner && CodeC10Track.header x job &&
  CodeC10Ranks.check (text x.file) job p && CodeC10Values.check x.file [] 3996 t &&
  CodeValues.all (previous x.file) t &&
  param t 4087 9 2 && param t 4087 23 1 && param t 4101 9 2 && param t 4101 6 5 &&
  CodeC10Walk.walk x.file [] 4101 3996 CodeC10Values.initial path

variable {x : Loaded} {t : Tree} {p : CodeRanks.Plan} {path : List Nat} {f : File}
  {s : Bank} {i j : Nat}

theorem incoming (ok : CodeC10Values.check f [] 3996 t = true)
    (guard : CodeValues.all (previous f) t = true)
    (prior : Run f [] 3996 i s) (step : j ∈ next f i s) :
    4087 < j → j ≤ 4101 → i+1 = j := by
  obtain ⟨_,hit,lower⟩ := CodeC10Values.invariant ok prior
  have before := CodeValues.found guard hit
  exact of_decide_eq_true (List.all_eq_true.mp before _ (CodeC10Values.narrow lower step))

theorem predecessor (ok : CodeC10Values.check f [] 3996 t = true)
    (guard : CodeValues.all (previous f) t = true)
    (ran : Run f [] 3996 j s) (lo : 4087 < j) (hi : j ≤ 4101) :
    ∃ a, Run f [] 3996 (j-1) a := by
  cases ran with
  | start => omega
  | @more i _ a _ prior step _ =>
    have same : j-1 = i := by have := incoming ok guard prior step lo hi; omega
    exact ⟨a,same.symm ▸ prior⟩

theorem earlier (ok : CodeC10Values.check f [] 3996 t = true)
    (guard : CodeValues.all (previous f) t = true)
    (ran : Run f [] 3996 j s) (lo : 4087 ≤ i) (le : i ≤ j) (hi : j ≤ 4101) :
    ∃ a, Run f [] 3996 i a := by
  induction le generalizing s with
  | refl => exact ⟨_,ran⟩
  | step le ih =>
    obtain ⟨a,before⟩ := predecessor ok guard ran (Nat.lt_succ_of_le (Nat.le_trans lo le)) hi
    exact ih before (by omega)

structure Verified (x : Loaded) : Prop where
  owned : x.file.owner = owner
  entry : CodeC10Track.header x job = true
  ranks : ∃ p, CodeC10Ranks.Valid (text x.file) job p
  linear : ∀ i j a, Run x.file [] 3996 i a → j ∈ next x.file i a →
    4087 < j → j ≤ 4101 → i+1 = j
  reaches : ∃ s, Run x.file [] 3996 4101 s
  register : ∀ a, Run x.file [] 3996 4087 a →
    a (.reg 9) = some (.param 2) ∧ a (.reg 23) = some (.param 1)
  mint : ∀ b, Run x.file [] 3996 4101 b →
    b (.reg 9) = some (.param 2) ∧ b (.reg 6) = some (.param 5) ∧
    ∀ i, 4087 ≤ i → i ≤ 4101 → ∃ a, Run x.file [] 3996 i a

theorem verified (cert : check x t p path = true) : Verified x := by
  simp only [check,param,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨name,entry⟩,rank⟩,ok⟩,line⟩,asset⟩,domain⟩,token⟩,supply⟩,walk⟩ := cert
  refine ⟨name,entry,⟨_,CodeC10Ranks.verified rank⟩,
    (fun _ _ _ => incoming ok line),CodeC10Walk.visit walk (.start (fun _ _ h => h)),?_,?_⟩
  · intro a ran
    exact ⟨CodeC10Values.value ok ran asset,CodeC10Values.value ok ran domain⟩
  · intro b ran
    exact ⟨CodeC10Values.value ok ran token,CodeC10Values.value ok ran supply,
      fun _ lo hi => earlier ok line ran lo hi (by decide)⟩

theorem sameAsset (ok : Verified x) (mint : Run x.file [] 3996 4101 s) :
    ∃ a, Run x.file [] 3996 4087 a ∧ s (.reg 9) = a (.reg 9) ∧
      a (.reg 23) = some (.param 1) ∧ s (.reg 6) = some (.param 5) := by
  obtain ⟨token,supply,prior⟩ := ok.mint s mint
  obtain ⟨a,before⟩ := prior 4087 (by decide) (by decide)
  obtain ⟨asset,domain⟩ := ok.register a before
  exact ⟨a,before,token.trans asset.symm,domain,supply⟩

/-- Keep the prior symbolic banks in reverse order so a witness cannot
    substitute a bank from another successful activation. -/
inductive History (f : File) : Nat → Bank → List (Nat × Bank) → Prop
  | start {a} : CodeFacts.Extends CodeC10Values.initial a → History f 3996 a []
  | more {i j a b ps} : History f i a ps → j ∈ next f i a →
      CodeFacts.Extends (CodeC10Values.step f [] i a) b → History f j b ((i,a)::ps)

variable {ps : List (Nat × Bank)}

theorem forget (h : History f j s ps) : Run f [] 3996 j s := by
  induction h with
  | start initial => exact .start initial
  | more _ step ext ih => exact .more ih step ext

theorem retain (h : Run f [] 3996 j s) : ∃ ps, History f j s ps := by
  induction h with
  | start initial => exact ⟨_,.start initial⟩
  | more _ step ext ih =>
    obtain ⟨_,prior⟩ := ih
    exact ⟨_,.more prior step ext⟩

theorem suffix (ok : Verified x) (h : History x.file j s ps)
    (lo : 4087 ≤ i) (lt : i < j) (hi : j ≤ 4101) :
    ∃ a, ps[j-1-i]? = some (i,a) ∧ History x.file i a (ps.drop (j-i)) := by
  induction h with
  | start => omega
  | @more k l a b tail prior step _ ih =>
    have eq := ok.linear k l a (forget prior) step (by omega) hi
    subst l
    by_cases e : i = k
    · subst i
      exact ⟨a,by simp,by simpa using prior⟩
    obtain ⟨v,cell,earlierPath⟩ := ih (by omega) (by omega)
    refine ⟨v,?_,?_⟩
    · rw [show k+1-1-i = (k-1-i)+1 by omega,List.getElem?_cons_succ]
      exact cell
    · rw [show k+1-i = (k-i)+1 by omega,List.drop_succ_cons]
      exact earlierPath

theorem sameHistory (ok : Verified x) (mint : History x.file 4101 s ps) :
    (∀ d, d < 14 → ∃ a, ps[d]? = some (4100-d,a) ∧
        History x.file (4100-d) a (ps.drop (d+1))) ∧
    ∃ a, ps[13]? = some (4087,a) ∧ History x.file 4087 a (ps.drop 14) ∧
      s (.reg 9) = a (.reg 9) ∧ a (.reg 23) = some (.param 1) ∧
      s (.reg 6) = some (.param 5) := by
  constructor
  · intro d hd
    obtain ⟨a,pos,earlierPath⟩ := suffix (i := 4100-d) ok mint (by omega) (by omega) (by decide)
    rw [show 4101-1-(4100-d) = d by omega] at pos
    rw [show 4101-(4100-d) = d+1 by omega] at earlierPath
    exact ⟨a,pos,earlierPath⟩
  · obtain ⟨a,hit,reg⟩ := suffix (i := 4087) ok mint (by decide) (by decide) (by decide)
    obtain ⟨token,supply,_⟩ := ok.mint s (forget mint)
    obtain ⟨asset,domain⟩ := ok.register a (forget reg)
    exact ⟨a,hit,reg,token.trans asset.symm,domain,supply⟩

end SoraSwap.CodeC10Issue

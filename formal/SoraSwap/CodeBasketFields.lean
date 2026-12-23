/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteLiterals

/-!
Complete the N3x quote field table with the two account fields and
five fee balances. Check the four public caller roots against the
certified directory and characterize reachable asset operations.
-/
namespace SoraSwap.CodeBasketFields
open CodeImage (File Root)
open CodePolicy (Loaded)
open CodeData (Field)

def extra : List Field := [
  ⟨9,"VaultAccount",none,10,.account⟩,
  ⟨11,"HubOwner",none,10,.account⟩,
  ⟨30,"FeeReserveUsdt",none,3,.quantity⟩,
  ⟨31,"FeeReserveUsdc",none,3,.quantity⟩,
  ⟨32,"FeeReserveKusd",none,3,.quantity⟩,
  ⟨33,"RedeemFeesAccrued",none,3,.quantity⟩,
  ⟨47,"MintFeesAccrued",none,3,.quantity⟩]

def fields := CodeQuoteLiterals.fields ++ extra

def schema (i : Nat) : Option Nat :=
  if [9,11].contains i then some 10
  else if [30,31,32,33,47].contains i then some 3
  else CodeQuoteIR.schema i

def typed (f : File) (a : Field) :=
  a.key = none ∧ CodeData.layout a ∈ StateLayout.fields f.owner ∧
    CodeBinding.stateKey f a.index = some a.name ∧ schema a.index = some a.schema ∧
    CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty)

instance (f : File) (a : Field) : Decidable (typed f a) := by
  unfold typed; infer_instance

/-- Unboxed zero and one and the five error numbers loaded from the
    scalar table. The error metadata and error reporting are separate. -/
def scalars : List (Nat × Nat) := [
  (0,0),(1,1),(7,621750500),(12,1277682305),(21,151701980),(35,1414078325),(44,2904226724)]

inductive Method where
  | deposit
  | burn
  | claim
  | tolerance
  deriving DecidableEq

def Method.name : Method → String
  | .deposit => "deposit_and_mint"
  | .burn => "burn_and_redeem"
  | .claim => "claim_fees"
  | .tolerance => "set_target_tolerance_bps"

def Method.pc : Method → Nat
  | .deposit => 805
  | .burn => 183
  | .claim => 580
  | .tolerance => 3074

/-- The directory tracks transfer, mint, burn, registration and dispatch.
    State writes, including the tolerance update, are outside this mask. -/
def Method.effects : Method → List Nat
  | .deposit => [0x2c,0x22]
  | .burn => [0x2c,0x23]
  | .claim => [0x2c]
  | .tolerance => []

def methods := [Method.deposit,.burn,.claim,.tolerance]

def named (rs : List Root) (m : Method) :=
  rs.any fun r => r.method == m.name && r.address == 4 * m.pc &&
    CodeImage.subjects.all fun id => CodeFlow.within (CodeFlow.need id) r.mask == m.effects.contains id

def check (x : Loaded) :=
  x.file.owner != CodeRecipes.hub ||
    extra.all (fun a => decide (typed x.file a)) &&
    scalars.all (fun p => CodeBinding.scalar x.file p.1 == some p.2) &&
    methods.all (named x.directory)

structure Checked (x : Loaded) : Prop where
  paths : ∀ a ∈ extra, typed x.file a
  raw : ∀ p ∈ scalars, CodeBinding.scalar x.file p.1 = some p.2
  roots : ∀ m, named x.directory m = true

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeRecipes.hub → Checked x

theorem verified {files : List Loaded} (ok : files.all check = true) : All files := by
  intro x mem hub
  have h := List.all_eq_true.mp ok x mem
  simp only [check,hub,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,fun m => h.2 m (by cases m <;> decide +kernel)⟩

theorem complete :
    (fields.map CodeData.layout).Perm (StateLayout.fields CodeRecipes.hub) ∧
    (fields.map Field.index).Nodup := by
  decide +kernel

theorem schema_iff {i tag : Nat} :
    schema i = some tag ↔ ∃ a ∈ fields, a.index = i ∧ a.schema = tag := by
  constructor
  · intro h
    have bound : i < 67 := by
      unfold schema CodeQuoteIR.schema at h
      repeat' split at h
      all_goals simp at * <;> omega
    have covered : (List.range 67).all (fun k =>
        match schema k with
        | none => true
        | some s => fields.any fun a => a.index == k && a.schema == s) = true := by decide +kernel
    have found := List.all_eq_true.mp covered i (List.mem_range.mpr bound)
    simpa only [h,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] using found
  · rintro ⟨a,mem,rfl,rfl⟩
    have valid : fields.all (fun p => schema p.index == some p.schema) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp valid a mem)

theorem extendsQuote {i tag : Nat} (h : CodeQuoteIR.schema i = some tag) : schema i = some tag := by
  unfold schema
  split
  · rename_i member
    simp at member
    rcases member with rfl | rfl <;> contradiction
  split
  · rename_i member
    simp at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> contradiction
  exact h

variable {x : Loaded}

theorem Checked.allFields (ok : Checked x) (q : CodeQuoteLiterals.Checked x)
    {a : Field} (mem : a ∈ fields) : typed x.file a := by
  rcases List.mem_append.mp mem with old | added
  · obtain ⟨scalar,member,name,tag,kind⟩ := q.paths _ old
    exact ⟨scalar,member,name,extendsQuote tag,kind⟩
  · exact ok.paths _ added

theorem Checked.field (ok : Checked x) (q : CodeQuoteLiterals.Checked x)
    {i tag : Nat} (h : schema i = some tag) :
    ∃ a ∈ fields, a.index = i ∧ a.schema = tag ∧ typed x.file a := by
  obtain ⟨a,mem,idx,tag⟩ := schema_iff.mp h
  exact ⟨a,mem,idx,tag,ok.allFields q mem⟩

theorem Checked.entry (ok : Checked x) (m : Method) :
    (m.name,4 * m.pc) ∈ CodeHeader.entries (CodeImage.header x.file) ∧
    m.pc < (CodeImage.text x.file).size ∧
    ∀ id ∈ CodeImage.subjects,
      CodeFlow.Possible (CodeImage.text x.file) m.pc id ↔ id ∈ m.effects := by
  have hit := ok.roots m
  simp only [named,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hit
  obtain ⟨r,hr,⟨name,address⟩,effects⟩ := hit
  have root := x.proof.all r hr
  unfold CodeImage.Complete at root
  rw [name,address,show 4 * m.pc / 4 = m.pc by omega] at root
  refine ⟨root.1,root.2.2.1,?_⟩
  intro id mem
  rw [root.2.2.2.1 id mem,effects id mem,List.contains_iff_mem]

end SoraSwap.CodeBasketFields

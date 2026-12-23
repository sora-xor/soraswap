/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteMachine
import SoraSwap.NumericFrame

/-!
Bind the indices recognized by the N3x quote interpreter to the local
image. State paths and their KSV1 descriptors must agree with the state
layout. Numeric pointers are decoded as complete canonical envelopes.
-/
namespace SoraSwap.CodeQuoteLiterals
open CodeImage (File)
open CodePolicy (Loaded)
open CodeQuoteIR (Shape Word Expr schema shape)
open NumericScalar (Scalar)

def fields : List CodeData.Field := [
  ⟨2,"TotalN3x",none,3,.quantity⟩,
  ⟨27,"BasketUsdt",none,3,.quantity⟩,
  ⟨28,"BasketUsdc",none,3,.quantity⟩,
  ⟨29,"BasketKusd",none,3,.quantity⟩,
  ⟨4,"HubInitialized",none,5,.integer⟩,
  ⟨50,"MintFeeBps",none,5,.integer⟩,
  ⟨62,"RedeemFeeBps",none,5,.integer⟩,
  ⟨63,"TargetUsdtBps",none,5,.integer⟩,
  ⟨64,"TargetUsdcBps",none,5,.integer⟩,
  ⟨65,"TargetKusdBps",none,5,.integer⟩,
  ⟨66,"TargetToleranceBps",none,5,.integer⟩,
  ⟨22,"N3xAsset",none,23,.asset⟩,
  ⟨24,"UsdtAsset",none,23,.asset⟩,
  ⟨25,"UsdcAsset",none,23,.asset⟩,
  ⟨26,"KusdAsset",none,23,.asset⟩]

def typed (f : File) (a : CodeData.Field) :=
  a.key = none ∧ CodeData.layout a ∈ StateLayout.fields f.owner ∧
    CodeBinding.stateKey f a.index = some a.name ∧ schema a.index = some a.schema ∧
    CodeOrigin.schema f a.schema (if a.ty = .integer then 0 else CodeData.fieldType a.ty)

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed; infer_instance

def numbers : List (Nat × Scalar) := [
  (6,⟨.integer,1,0⟩),(13,⟨.integer,28,0⟩),(20,⟨.quantity,0,0⟩),
  (55,⟨.integer,0,0⟩),(59,⟨.integer,10000,0⟩),(75,⟨.quantity,10^46,0⟩),
  (51,⟨.decimal,10000,0⟩),(53,⟨.decimal,1,0⟩),(83,⟨.decimal,10^28,0⟩)]

def bytes (f : File) (i : Nat) :=
  CodeBinding.fieldBytes f (CodeBinding.start f i) (CodeBinding.finish f i - CodeBinding.start f i)

def numeric (f : File) (i : Nat) (v : Scalar) :=
  CodeData.literal f i (0x010000 + 256 * NumericFrame.tag v.kind)
    (NoritoChecksum.read ([0x4e,0x52,0x54,0x30,0,0] ++ NumericFrame.schema v.kind ++ [0])) 0 ∧
  NumericFrame.parse (bytes f i) = some v

instance (f : File) (i : Nat) (v : Scalar) : Decidable (numeric f i v) := by
  unfold numeric; infer_instance

def views : List (String × Shape) := [
  ("quote_mint",⟨2664,80,3,1⟩),("quote_redeem",⟨2690,96,1,1⟩),
  ("quote_redemption_assets",⟨2724,80,1,3⟩)]

def named (x : Loaded) (v : String × Shape) :=
  decide (shape v.2.root = some v.2) && x.directory.any fun r =>
    r.method == v.1 && r.address == 4 * v.2.root && r.mask == 0

def check (x : Loaded) :=
  x.file.owner != CodeRecipes.hub ||
    fields.all (fun a => decide (typed x.file a)) &&
    numbers.all (fun n => decide (numeric x.file n.1 n.2)) && views.all (named x)

structure Checked (x : Loaded) : Prop where
  paths : ∀ a ∈ fields, typed x.file a
  literals : ∀ n ∈ numbers, numeric x.file n.1 n.2
  roots : ∀ v ∈ views, named x v = true

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeRecipes.hub → Checked x

theorem verified {files : List Loaded} (ok : files.all check = true) : All files := by
  intro x mem hub
  have h := List.all_eq_true.mp ok x mem
  simp only [check,hub,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem numeric.canonical {f : File} {i : Nat} {v : Scalar} (h : numeric f i v) :
    NumericScalar.Valid v ∧ NumericFrame.envelope v = bytes f i := by
  exact NumericFrame.exact.mp h.2

variable {x : Loaded}

theorem Checked.view (ok : Checked x) {name : String} {s : Shape} (mem : (name,s) ∈ views) :
    shape s.root = some s ∧ (name,4 * s.root) ∈ CodeHeader.entries (CodeImage.header x.file) ∧
    s.root < (CodeImage.text x.file).size ∧
    ∀ id ∈ CodeImage.subjects, ¬CodeFlow.Possible (CodeImage.text x.file) s.root id := by
  have h := ok.roots _ mem
  simp only [named,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨sh,r,hr,⟨method,address⟩,mask⟩ := h
  have complete := x.proof.all r hr
  unfold CodeImage.Complete at complete
  rw [method,address,mask,show 4 * s.root / 4 = s.root by omega] at complete
  refine ⟨sh,complete.1,complete.2.2.1,?_⟩
  have excluded : CodeImage.subjects.all (fun id => !CodeFlow.within (CodeFlow.need id) 0) =
      true := by decide +kernel
  intro id member reachable
  have impossible := List.all_eq_true.mp excluded id member
  rw [(complete.2.2.2.1 id member).mp reachable] at impossible
  contradiction

/-- Every successful schema match has a checked scalar path and descriptor. -/
theorem Checked.field (ok : Checked x) {i tag : Nat} (h : schema i = some tag) :
    ∃ a ∈ fields, a.index = i ∧ a.schema = tag ∧ typed x.file a := by
  have bound : i < 67 := by
    unfold schema at h
    repeat' split at h
    all_goals simp at * <;> omega
  have covered : (List.range 67).all (fun k =>
      match schema k with
      | none => true
      | some s => fields.any fun a => a.index == k && a.schema == s) = true := by decide +kernel
  have found := List.all_eq_true.mp covered i (List.mem_range.mpr bound)
  simp only [h,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at found
  obtain ⟨a,mem,idx,tag⟩ := found
  exact ⟨a,mem,idx,tag,ok.paths a mem⟩

/-- The word evaluator uses integer values and ledger units for quantities. -/
theorem Checked.word (ok : Checked x) {i : Nat} {e : Expr} (h : (Word.literal i).expr = some e) :
    ∃ v n, numeric x.file i v ∧ e = .num n ∧
      (NumericScalar.value v = .integer n ∨ NumericScalar.value v = .quantity n) := by
  unfold Word.expr at h
  split at h <;> cases h
  all_goals rename_i _ same; cases same
  · exact ⟨_,_,ok.literals (6,⟨.integer,1,0⟩) (by decide +kernel),rfl,by decide +kernel⟩
  · exact ⟨_,_,ok.literals (13,⟨.integer,28,0⟩) (by decide +kernel),rfl,by decide +kernel⟩
  · exact ⟨_,_,ok.literals (20,⟨.quantity,0,0⟩) (by decide +kernel),rfl,by decide +kernel⟩
  · exact ⟨_,_,ok.literals (55,⟨.integer,0,0⟩) (by decide +kernel),rfl,by decide +kernel⟩
  · exact ⟨_,_,ok.literals (59,⟨.integer,10000,0⟩) (by decide +kernel),rfl,by decide +kernel⟩
  · exact ⟨_,_,ok.literals (75,⟨.quantity,10^46,0⟩) (by decide +kernel),rfl,by decide +kernel⟩

open CodeQuoteMachine (service)
variable {s : CodeQuoteIR.State} {w : Word}

theorem Checked.unpack (ok : Checked x) (h : service s 0x10036 = some w) :
    ∃ a ∈ fields, typed x.file a ∧ s.reg 10 = .literal a.schema ∧
      s.reg 11 = .raw a.index ∧ w = .unpack a.index := by
  cases ha : s.reg 10 <;> simp [service,ha] at h
  cases hb : s.reg 11 <;> simp [hb,guard] at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  rename_i accepted
  obtain ⟨a,mem,idx,tag,proof⟩ := ok.field accepted
  exact ⟨a,mem,proof,by rw [tag],by rw [idx],by rw [idx,h]⟩

theorem Checked.weight (ok : Checked x) (h : service s 0x10124 = some w) :
    s.reg 11 = .literal 83 ∧ numeric x.file 83 ⟨.decimal,10^28,0⟩ ∧
    ∃ q, s.reg 10 = .decimalQty q ∧ w = .weight q := by
  cases ha : s.reg 10 <;> simp [service,ha,guard] at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  exact ⟨by assumption,ok.literals (83,⟨.decimal,10^28,0⟩) (by decide +kernel),_,rfl,h.symm⟩

theorem Checked.floor (ok : Checked x) (h : service s 0x10147 = some w) :
    s.reg 11 = .literal 53 ∧ numeric x.file 53 ⟨.decimal,1,0⟩ ∧
    s.reg 13 = .immediate 2 ∧ s.reg 14 = .immediate 0 ∧
    ∃ q scale, (s.reg 10).expr = some q ∧ (s.reg 12).expr = some scale ∧
      w = .value (.floor q scale) := by
  simp [service,guard] at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  rename_i settings
  obtain ⟨q,hq,scale,hs,out⟩ := h
  exact ⟨settings.1,ok.literals (53,⟨.decimal,1,0⟩) (by decide +kernel),
    settings.2.1,settings.2.2,q,scale,hq,hs,out.symm⟩

theorem Checked.fee (ok : Checked x) {rate : Expr} (r : s.reg 11 = .decimalInt rate)
    (h : service s 0x10150 = some w) :
    s.reg 12 = .literal 51 ∧ numeric x.file 51 ⟨.decimal,10000,0⟩ ∧
    s.reg 14 = .immediate 2 ∧ s.reg 15 = .immediate 0 ∧
    ∃ q scale, (s.reg 10).expr = some q ∧ (s.reg 13).expr = some scale ∧
      w = .value (.rounded q rate (.num 10000) scale) := by
  simp [service,r,guard] at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  rename_i settings
  obtain ⟨q,hq,scale,hs,out⟩ := h
  split at out <;> try contradiction
  rename_i _ eq arg
  cases eq
  exact ⟨arg,ok.literals (51,⟨.decimal,10000,0⟩) (by decide +kernel),
    settings.1,settings.2,q,scale,hq,hs,(Option.some.inj out).symm⟩

end SoraSwap.CodeQuoteLiterals

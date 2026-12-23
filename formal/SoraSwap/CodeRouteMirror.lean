/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteMirrorMachine

/-!
Certify both public views against the compiled image. The missing-entry
abort publishes the contract error table from literal 2 and code 14.
The same error table must appear in the router's CNTR declaration.
-/
namespace SoraSwap.CodeRouteMirror
open CodeImage (File)
open CodePolicy (Loaded)
open CodeQuoteLiterals (numeric)
open CodeRouteRecord (metadata sameBytes sized identifier vector callable)
open CodeBinding (Within kind size start data body contents payload)
open CodeHeader (part)
open NoritoChecksum (little read crc)

def errors := [
  "IdenticalAssets","InvalidFeePips","InvalidAmount","InvalidMinOut",
  "InvalidDirection","InvalidBinStep","InvalidBinId","InvalidReserve",
  "RouterAccountIsOwner","RouterOwnerMismatch","RouterGuardianMismatch",
  "RouterPaused","InvalidPaused","SwapHistoryMissing","UnexpectedDefaultFee",
  "InvalidTransferPermission","AssetDefinitionMissing"]

def errorTable :=
  sized (identifier "DlmmRouter::DlmmRouterError") ++
    sized (vector ((errors.zipIdx 1).map (fun (s,k) => sized (identifier s) ++ sized (little 4 k))))

def declared (f : File) : Bool :=
  match metadata f 11 with
  | none => false
  | some h =>
    h.size ≥ 8 && part h.raw 0 8 == 3 &&
      match CodeHeader.next ⟨h.size - 8,h.raw >>> 64⟩ with
      | none => false
      | some (row,tail) => sameBytes row errorTable &&
        match CodeHeader.skip 2 tail with
        | none => false
        | some last => last.size == 0

/-- This blob occupies four hash blocks. Check the entire two-byte
    big-endian TLV length along with the Norito CRC and marked digest. -/
def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 497 ∧
    part f.raw (start f 2) 7 = 0xf1010000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 457 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 497) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral; infer_instance

theorem missingCode : errors[14 - 1]? = some "SwapHistoryMissing" := by decide +kernel

def fields : List CodeData.Field := ⟨0,"RouterOwner",none,1,.account⟩ :: CodeRouteRecord.fields

/-- The mirror's result is a tuple node with six typed leaves. CS1
    counts all seven nodes. The returned value occupies six words. -/
def signatures (f : File) :=
  callable f counter [] [[5,0]] &&
  callable f {mirror with results := mirror.results + 1} [[5,0]]
    [[1,6,0,0,0],[5,7],[5,0],[5,2],[5,2],[5,2],[5,0]]

def check (f : File) :=
  fields.all (fun a => decide (CodeRouteRecord.typed f a)) &&
    decide (numeric f 6 ⟨.integer,0,0⟩ ∧ numeric f 29 ⟨.quantity,0,0⟩) &&
    decide (CodeBinding.scalar f 3 = some 1 ∧ CodeBinding.scalar f 28 = some 6) &&
    decide (errorLiteral f) && signatures f &&
    decide (extractHead f = some [.scalar 19]) && decide (extract f = some expected)

def views := [("swap_history_head",counter),("mirror_swap_history",mirror)]

def named (x : Loaded) (v : String × CodeQuoteIR.Shape) :=
  x.directory.any fun r => r.method == v.1 && r.address == 4 * v.2.root && r.mask == 0

def scan (x : Loaded) :=
  x.file.owner != CodeSwap.owner || check x.file && views.all (named x)

structure Bound (f : File) : Prop where
  paths : ∀ a ∈ fields, CodeRouteRecord.typed f a
  zeros : numeric f 6 ⟨.integer,0,0⟩ ∧ numeric f 29 ⟨.quantity,0,0⟩
  counts : CodeBinding.scalar f 3 = some 1 ∧ CodeBinding.scalar f 28 = some 6
  error : errorLiteral f
  roles : signatures f = true
  head : extractHead f = some [.scalar 19]
  row : extract f = some expected

structure Checked (x : Loaded) : Prop where
  bound : Bound x.file
  roots : ∀ v ∈ views, named x v = true

def All (files : List Loaded) := ∀ x ∈ files, x.file.owner = CodeSwap.owner → Checked x

theorem checked {f : File} (ok : check f = true) : Bound f := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1.1,ok.1.1.1.1.1.2,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem verified {files : List Loaded} (ok : files.all scan = true) : All files := by
  intro x mem router
  have h := List.all_eq_true.mp ok x mem
  simp only [scan,router,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨checked h.1,h.2⟩

theorem Checked.view {x : Loaded} (ok : Checked x) {name : String} {s : CodeQuoteIR.Shape}
    (mem : (name,s) ∈ views) :
    (name,4 * s.root) ∈ CodeHeader.entries (CodeImage.header x.file) ∧
    s.root < (CodeImage.text x.file).size ∧
    ∀ id ∈ CodeImage.subjects, ¬CodeFlow.Possible (CodeImage.text x.file) s.root id := by
  have h := ok.roots _ mem
  simp only [named,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨r,hr,⟨method,address⟩,mask⟩ := h
  have complete := x.proof.all r hr
  unfold CodeImage.Complete at complete
  rw [method,address,mask,show 4 * s.root / 4 = s.root by omega] at complete
  refine ⟨complete.1,complete.2.2.1,?_⟩
  have excluded : CodeImage.subjects.all (fun id => !CodeFlow.within (CodeFlow.need id) 0) =
      true := by decide +kernel
  intro id member reachable
  have impossible := List.all_eq_true.mp excluded id member
  rw [(complete.2.2.2.1 id member).mp reachable] at impossible
  contradiction

end SoraSwap.CodeRouteMirror

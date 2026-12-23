/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSaleFlow
import SoraSwap.CodeOrigins
import SoraSwap.AssetSignatures

/-!
The arguments of the initial registration and mint in create_token_sale.
Check the ABI order, public directory, both sites and all paths that
can supply those sites. A history reaching the mint contains the earlier
registration. Both use the same asset from the entry argument table.
-/
namespace SoraSwap.CodeSale
open CodePolicy (Loaded number)
open CodeImage (text Root)
open CodeCatalog (Card book)
open CodePassage (History previous)
open CodeSaleWords (Field Changes index replay)
open CodeSaleFlow (outer Origin)
open CodeOrigins (Bound)
open CodeTargets (Hash Directory)
open CodeSelection (Algebra)
open CodeDelivery (Preserves observe values)

def owner := "launchpad.sale_factory"
def method := "create_token_sale"

def registration : Card :=
  ⟨owner,method,0,4562,.register,0,[("sale_asset",.reg 9),("owning_domain",.reg 23)]⟩

def issuance : Card :=
  ⟨owner,method,1,4581,.mint,9,
    [("FactoryAccount",.state 32 33),("sale_asset",.reg 9),("initial_supply",.reg 6)]⟩

def parameter : Field → AssetABI.Param
  | .domain => ⟨"owning_domain",.domain⟩
  | .asset => ⟨"sale_asset",.asset⟩
  | .supply => ⟨"initial_supply",.quantity⟩

def catalog :=
  let name := owner ++ "." ++ method
  let names := [Field.domain,.asset,.supply]
  let signature := AssetSignatures.all.find? fun s => s.root == name
  let writer := AssetBinding.get AssetBindings.all name
  decide (book.filter (fun c => c.name == name) = [registration,issuance]) &&
    signature.any fun s => writer.any fun f =>
      decide (s.keys = f.params ∧ f.writes = [registration.write,issuance.write]) &&
        names.all fun k => decide (s.params[index k]? = some (parameter k))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem catalogued : catalog = true ∧ registration ∈ book ∧ issuance ∈ book := by
  decide +kernel

def header (x : Loaded) :=
  (x.directory.any fun r => r.address == 17768 && r.method == method) &&
  (x.directory.all fun r => !outer (r.address / 4) ||
    (r.address / 4 == 4442 && r.method == method))

def present (x : Loaded) (c : Card) :=
  c.pc < (text x.file).size &&
    decide (CodeFlow.instruction (text x.file) c.pc = .host (number c.op))

def check (x : Loaded) :=
  header x && present x registration && present x issuance && CodeSaleFlow.check (text x.file)

def scan (files : List Loaded) :=
  (files.any fun x => x.file.owner == owner) &&
    files.all fun x => x.file.owner != owner || check x

structure Verified (x : Loaded) : Prop where
  owns : x.file.owner = owner
  entry : ∃ r ∈ x.directory, r.address = 17768 ∧ r.method = method
  root : ∀ r ∈ x.directory, outer (r.address / 4) = true →
    r.address / 4 = 4442 ∧ r.method = method
  reg : CodePhysical.Has x registration.pc (number registration.op)
  mint : CodePhysical.Has x issuance.pc (number issuance.op)
  paths : CodeSaleFlow.Checked (text x.file)

structure All (files : List Loaded) : Prop where
  existsImage : ∃ x ∈ files, x.file.owner = owner
  valid : ∀ x ∈ files, x.file.owner = owner → Verified x

variable {files : List Loaded} {x : Loaded} {c : Card}
  {bundle : List AssetAccess.Entry} {hash : Hash} {dir : Directory}
  {r : Root} {stack prior : List Nat}

theorem verified (ok : scan files = true) : All files := by
  simp only [scan,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,?_⟩
  intro y member name
  have passed : check y = true := by simpa [name] using ok.2 y member
  simp only [check,header,present,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at passed
  obtain ⟨⟨⟨⟨entry,root⟩,reg⟩,mint⟩,paths⟩ := passed
  exact ⟨name,entry,fun a mem hit => (root a mem).resolve_left (by simp [hit]),
    ⟨reg.1,reg.2,by decide⟩,⟨mint.1,mint.2,by decide⟩,CodeSaleFlow.checked paths⟩

theorem located (ok : CodeOrigins.Result files bundle hash dir) (member : x ∈ files)
    (hit : CodePhysical.Has x c.pc (number c.op)) (known : c ∈ book)
    (name : c.owner = x.file.owner) : Bound x c := by
  obtain ⟨d,bind,pc,_⟩ := ok.direct x member c.pc c.op hit
  obtain ⟨listed,owned⟩ := CodeEntry.member.mp bind.member
  exact (CodeOrigins.address listed known (owned.trans name.symm) pc) ▸ bind

theorem sites (all : All files) (ok : CodeOrigins.Result files bundle hash dir)
    (member : x ∈ files) (name : x.file.owner = owner) :
    Verified x ∧ Bound x registration ∧ Bound x issuance := by
  have valid := all.valid x member name
  exact ⟨valid,located ok member valid.reg catalogued.2.1 name.symm,
    located ok member valid.mint catalogued.2.2 name.symm⟩

theorem start (ok : Verified x) (root : r ∈ x.directory) {pc : Nat}
    (here : outer pc = true)
    (path : History (text x.file) (r.address / 4) ⟨pc,stack⟩ prior) :
    r.method = method ∧ Origin (text x.file) (r.address / 4) ⟨pc,stack⟩ prior := by
  have fromEntry := ok.root r root
  have origin := CodeSaleFlow.history ok.paths (fun active => (fromEntry active).1)
    (fun s run => ((x.proof.all _ root).2.2.2.2 s run).1) path
    (by simp [CodeSaleFlow.active,here])
  exact ⟨(fromEntry (by rw [origin.1]; rfl)).2,origin⟩

def window (c : Card) (before : List Nat) :=
  previous c.pc (CodePublish.width (number c.op)) ++
    (previous (CodeOrigin.stop c) c.count ++ before)

def afterRegister (before : List Nat) := registration.pc :: window registration before

theorem registered (ok : Verified x) (reg : Bound x registration) (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨registration.pc,stack⟩ prior) :
    ∃ before saved, prior = window registration before ∧ r.method = method ∧
      Origin (text x.file) (r.address / 4) ⟨4549,saved⟩ before := by
  obtain ⟨_,before,saved,split,earlier⟩ := reg.history r root _ _ rfl path
  exact ⟨before,saved,split,start ok root rfl earlier⟩

theorem sequence (ok : Verified x) (reg : Bound x registration) (mint : Bound x issuance)
    (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨issuance.pc,stack⟩ prior) :
    ∃ before saved held, prior = window issuance (afterRegister before) ∧ r.method = method ∧
      History (text x.file) (r.address / 4) ⟨registration.pc,[]⟩ (window registration before) ∧
      Origin (text x.file) (r.address / 4) ⟨4549,saved⟩ before ∧
      Origin (text x.file) (r.address / 4) ⟨4563,held⟩ (afterRegister before) := by
  obtain ⟨_,first,held,split,earlier⟩ := mint.history r root _ _ rfl path
  have origin := (start ok root (pc := 4563) rfl earlier).2
  obtain ⟨pre,eq,registrationPath⟩ := origin.2.2.1 rfl
  obtain ⟨before,saved,cut,name,sale⟩ := registered ok reg root registrationPath
  subst first pre
  exact ⟨before,saved,held,split,name,registrationPath,sale,origin⟩

end SoraSwap.CodeSale


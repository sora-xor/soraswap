/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageEvidence

/-!
Finite capture of address bindings, import slots and decoded code replies.
No missing import defaults to the caller. No duplicate identity shadows
another response. An address may share its file with other instances.
-/
namespace SoraSwap.ImageData
open ImageCatalog (Plan)
open ImageEvidence (Instance Snapshot Reply)
open ComparedImages (Image)

structure Row where
  instanceInfo : Instance
  slots : List (String × String)

structure Capture where
  network : List UInt8
  bindings : List Row
  artifacts : List Reply

def key (r : Reply) := (r.space,r.hash)
def identity (i : Instance) := (i.space,i.code.codeHash)

def snapshot (c : Capture) : Snapshot where
  network := c.network
  rows := c.bindings.map Row.instanceInfo
  bytes space hash := c.artifacts.find? fun r => decide (key r = (space,hash))
  imported address name := do
    let row ← c.bindings.find? (fun r => decide (r.instanceInfo.address = address))
    row.slots.lookup name

def complete (c : Capture) :=
  decide ((c.artifacts.map key).Nodup) &&
    c.artifacts.all (fun r => (snapshot c).rows.any (fun i => decide (identity i = key r))) &&
    (snapshot c).rows.all (fun a => (snapshot c).rows.all (fun b =>
      decide (identity a = identity b → a.code.abiHash = b.code.abiHash)))

def slots (plan : Plan) (c : Capture) :=
  c.bindings.all fun r => decide (r.slots.map Prod.fst).Nodup &&
    plan.any fun s => decide (s.name = r.instanceInfo.contract ∧ r.slots.map Prod.fst = s.targets)

def verify (plan : Plan) (files : List Image) (c : Capture) :=
  complete c && slots plan c && ImageEvidence.check plan files (snapshot c)

variable {plan : Plan} {files : List Image} {c : Capture}

structure Verified (plan : Plan) (files : List Image) (c : Capture) : Prop where
  accepted : ImageEvidence.Accepted plan files (snapshot c)
  distinct : (c.artifacts.map key).Nodup
  used : ∀ r ∈ c.artifacts, ∃ i ∈ (snapshot c).rows, identity i = key r
  abi : ∀ a ∈ (snapshot c).rows, ∀ b ∈ (snapshot c).rows,
    identity a = identity b → a.code.abiHash = b.code.abiHash
  links : ∀ r ∈ c.bindings, (r.slots.map Prod.fst).Nodup ∧
    ∃ s ∈ plan, s.name = r.instanceInfo.contract ∧ r.slots.map Prod.fst = s.targets

theorem verify_iff : verify plan files c = true ↔ Verified plan files c := by
  simp only [verify,complete,slots,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,ImageEvidence.check_iff]
  exact ⟨fun ⟨⟨⟨⟨distinct,used⟩,abi⟩,links⟩,accepted⟩ => ⟨accepted,distinct,used,abi,links⟩,
    fun h => ⟨⟨⟨⟨h.distinct,h.used⟩,h.abi⟩,h.links⟩,h.accepted⟩⟩

theorem Verified.file (h : Verified plan files c) {r : Reply} (seen : r ∈ c.artifacts) :
    r.network = c.network ∧ ∃ i ∈ (snapshot c).rows, identity i = key r ∧
      ∃ s image, ImageEvidence.Bound plan files (snapshot c) i s image ∧ image.hex = r.hex := by
  obtain ⟨i,row,same⟩ := h.used _ seen
  obtain ⟨s,image,bound,_⟩ := h.accepted.each _ row
  have recorded := bound.bytes
  unfold ImageEvidence.recorded snapshot at recorded
  dsimp only at recorded
  have actual := List.mem_of_find?_eq_some recorded
  have unique : (⟨c.network,i.space,i.code.codeHash,image.hex⟩ : Reply) = r :=
    ImageCatalog.unique h.distinct actual seen same
  exact ⟨(congrArg Reply.network unique).symm,i,row,same,s,image,bound,congrArg Reply.hex unique⟩

theorem Verified.imported (h : Verified plan files c) {r : Row} (seen : r ∈ c.bindings)
    (callee : String) :
    (snapshot c).imported r.instanceInfo.address callee = r.slots.lookup callee := by
  have nd := h.accepted.unique
  simp only [snapshot,List.map_map] at nd
  have read : c.bindings.find? (fun t => decide (t.instanceInfo.address = r.instanceInfo.address)) =
      some r := by
    cases atAddr : c.bindings.find? (fun t => decide (t.instanceInfo.address = r.instanceInfo.address)) with
    | none => have := List.find?_eq_none.mp atAddr r seen; simp at this
    | some t =>
      have eq := List.find?_some atAddr
      exact congrArg some (ImageCatalog.unique nd (List.mem_of_find?_eq_some atAddr) seen
        (of_decide_eq_true eq))
  simp [snapshot,read]

end SoraSwap.ImageData

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinPriceMachine
import SoraSwap.CodeBinTable

/-!
The price fragments, surrounding quote path and router scale helper
are checked on the same image and entrypoint. Include an existence
witness and require the unique read-only source role in the bundle.
-/
namespace SoraSwap.CodeBinBundle
open CodeImage (File)
open CodePolicy (Loaded)
open CodeTargets (Hash Directory)
open AssetAccess (Entry)
open CodeRouteBundle (matchesRole)

structure Checked (f : File) : Prop where
  route : CodeRouteTable.Verified f
  quoteBody : CodeBinTable.Verified f
  loop : CodeBinPrice.check f = true

def role : String × Bool × AssetAccess.Role := ("quote_bin",false,.anyone)

def scan (x : Loaded) :=
  CodeBinTable.scan x && (x.file.owner != CodeSwap.owner || CodeBinPrice.check x.file)

structure Bound (x : Loaded) : Prop extends Checked x.file where
  router : x.file.owner = CodeSwap.owner
  named : CodeBinTable.named x = true

structure Bundle (files : List Loaded) (bundle : List Entry) : Prop where
  present : ∃ x ∈ files, Bound x
  all : ∀ x ∈ files, x.file.owner = CodeSwap.owner → Bound x
  access : matchesRole bundle role

theorem verified {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}
    (routes : CodeRouteBundle.Bundle files bundle hash dir)
    (ok : files.all scan = true) (access : matchesRole bundle role) :
    Bundle files bundle := by
  have all (x : Loaded) (mem : x ∈ files) (router : x.file.owner = CodeSwap.owner) : Bound x := by
    have h := List.all_eq_true.mp ok x mem
    simp only [scan,CodeBinTable.scan,router,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at h
    exact ⟨⟨(routes.all x mem router).routes.toVerified,CodeBinTable.verified h.1.2,h.2⟩,
      router,h.1.1⟩
  obtain ⟨x,mem,valid⟩ := routes.present
  exact ⟨⟨x,mem,all x mem valid.routes.router⟩,all,access⟩

end SoraSwap.CodeBinBundle

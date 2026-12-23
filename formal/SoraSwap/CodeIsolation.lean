/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePrincipal

/-!
An observer of the principal host arguments sees exactly the incoming
argument values, even across two different sites and pointer encodings.
The result concerns a fixed operation after both setups are reached.
It makes no claim that any of those values are safe to disclose.
-/
namespace SoraSwap.CodeIsolation
open CodePolicy (Loaded number)
open CodePublish (Primitives Verified words inputs original frame run)
open AssetAccess (Entry Op)
open CodeTargets (Hash Directory)

structure Context (α β : Type) where
  host : Primitives α
  reg : Nat → α
  view : α → β

variable {α β γ : Type}

def Keeps (a : Context α β) (id : Nat) :=
  ∀ i v, (inputs id a.reg)[i]? = some v →
    a.view (a.host.publish i v) = a.view v

def Fixed (a : Context α β) (b : Context γ β) (id : Nat) :=
  id = 0x20 →
    a.view (a.host.literal 99) = b.view (b.host.literal 99) ∧
    a.view (a.host.number 29) = b.view (b.host.number 29) ∧
    a.view (a.host.number 1) = b.view (b.host.number 1)

def observe (x : Loaded) (pc id : Nat) (a : Context α β) :=
  (run a.host a.reg (words x.file pc id)).map fun s => (frame id s.reg).map a.view

def incoming (id : Nat) (a : Context α β) := (inputs id a.reg).map a.view

variable {x y : Loaded} {pc q id : Nat} {a : Context α β} {b : Context γ β}

theorem delivered (site : Verified x.file pc id) (keep : Keeps a id) :
    observe x pc id a = some ((original id a.host a.reg).map a.view) := by
  obtain ⟨s,ran,h⟩ := site.execute _ a.host a.reg
  unfold observe
  rw [ran,Option.map_some,h.preserves _ a.view (by rw [h.order]; exact keep)]

theorem exact (left : Verified x.file pc id) (right : Verified y.file q id)
    (fixed : Fixed a b id) (ha : Keeps a id) (hb : Keeps b id) :
    observe x pc id a = observe y q id b ↔ incoming id a = incoming id b := by
  rw [delivered left ha,delivered right hb,Option.some.injEq]
  by_cases sale : id = 0x20
  · obtain ⟨name,spec,once⟩ := fixed sale
    simp [incoming,inputs,original,sale,name,spec,once]
  · simp [incoming,inputs,original,sale]

/-- No need to assume the selected sites have the right publication
    sequences. The bundle theorem supplies them from the physical PCs. -/
theorem across {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}
    (ok : CodePrincipal.Result files bundle hash dir) (op : Op)
    (lx : x ∈ files) (ly : y ∈ files)
    (left : CodePhysical.Has x pc (number op)) (right : CodePhysical.Has y q (number op))
    (fixed : Fixed a b (number op)) (ha : Keeps a (number op)) (hb : Keeps b (number op)) :
    observe x pc (number op) a = observe y q (number op) b ↔
      incoming (number op) a = incoming (number op) b :=
  exact (ok.direct _ lx _ _ left).frame (ok.direct _ ly _ _ right).frame fixed ha hb

end SoraSwap.CodeIsolation

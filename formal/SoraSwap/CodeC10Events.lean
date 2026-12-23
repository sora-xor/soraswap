/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Coverage
import SoraSwap.CodePublicLog

/-!
At a principal call, an observer sees the operation, each published TLV
and the final frame, in order. Recover the TLV sequence just from the
frame. No uniqueness of pointers, spelling of names or fixed registration
metadata is required for this result.
-/
namespace SoraSwap.CodeC10Events
open CodeCatalog (Card)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Image (Root text)
open CodeC10TargetFlow (Sequential History)
open CodeC10Launch (Frame Packet)
open CodeC10Visible (observe)
open CodePolicy (number)
open CodeDelivery (Preserves values)
open AssetAccess (Entry Op)

structure Event (α β : Type) where
  image : Loaded
  card : Card
  entry : Root
  stack : List Nat
  prior : List Nat
  machine : Frame α β

variable {α β γ : Type} {files : List Loaded} {bundle : List Entry} {table : Table}

structure Valid (files : List Loaded) (e : Event α β) : Prop where
  file : e.image ∈ files
  record : e.card ∈ CodeC10Entry.cards e.image
  root : e.entry ∈ e.image.directory
  path : History (text e.image.file) (e.entry.address / 4) ⟨e.card.pc,e.stack⟩ e.prior
  fetched : CodeC10Control.instruction (text e.image.file) e.card.pc = .host (number e.card.op)
  keep : Preserves e.card e.machine.a e.machine.p e.machine.view

def Admitted (files : List Loaded) (xs : List (Event α β)) := ∀ e ∈ xs, Valid files e

def observed (e : Event α β) :=
  (e.card.op,observe e.image.file e.card e.machine.a e.machine.p e.machine.view)

def service (e : Event α β) := (e.card.op,(observed e).2.map Prod.snd)

def publish : Op → List β → List β
  | .register,[asset,_,_,_,domain] => [asset,domain]
  | _,xs => xs

def expand (p : Op × Option (List β)) : Op × Option (Packet β) :=
  (p.1,p.2.map fun xs => (publish p.1 xs,xs))

variable {e : Event α β} {xs : List (Event α β)} {ys : List (Event γ β)}

theorem site (ok : CodeC10Coverage.Verified files bundle table) (h : Valid files e) :
    CodeC10Coverage.Covered files table e.image e.card ∧
    Sequential (text e.image.file) (e.entry.address / 4) e.card.pc
      (CodeC10Entry.span e.card) e.prior ∧ CodeC10Origin.Selected e.image.file e.card := by
  have direct : CodePublish.Direct (number e.card.op) := by
    generalize e.card.op = op
    cases op <;> decide
  obtain ⟨_,_,_,_,_,_,straight,_,covered,unique⟩ :=
    CodeC10Coverage.reached ok h.file h.root h.path direct h.fetched
  obtain ⟨card,owner⟩ := CodeC10Entry.member.mp h.record
  have eq := unique _ card owner rfl
  obtain ⟨_,checked⟩ := CodeC10Entry.find ok.delivery.writers.checked h.file
  exact ⟨eq.symm ▸ covered,eq.symm ▸ straight,(checked.operands _ h.record).1⟩

theorem disclosed (ok : CodeC10Coverage.Verified files bundle table) (h : Valid files e) :
    observed e = expand (service e) ∧
    ∃ frame, (service e).2 = some frame ∧ frame.length = CodePublicFrame.width e.card.op ∧
      publish e.card.op frame = (values e.card e.machine.a).map e.machine.view := by
  obtain ⟨b,seen,inputs⟩ := CodeC10Launch.logged ok.delivery.writers h.file h.record e.machine h.keep
  have same : publish e.card.op
      ((CodeC10Publish.original (number e.card.op) e.machine.p b).map e.machine.view) =
      (values e.card e.machine.a).map e.machine.view := by
    rw [← inputs]
    generalize e.card.op = op
    cases op <;> rfl
  simp only [service,observed,seen,Option.map_some,expand,same]
  refine ⟨trivial,_,rfl,?_,same⟩
  rw [List.length_map]
  generalize e.card.op = op
  cases op <;> rfl

theorem trace (ok : CodeC10Coverage.Verified files bundle table) (h : Admitted files xs) :
    xs.map observed = (xs.map service).map expand := by
  rw [List.map_map]
  exact List.map_congr_left fun a m => (disclosed ok (h a m)).1

theorem exact (ok : CodeC10Coverage.Verified files bundle table)
    (l : Admitted files xs) (r : Admitted files ys) :
    xs.map observed = ys.map observed ↔ xs.map service = ys.map service := by
  constructor
  · intro same
    have project := congrArg (List.map fun p => (p.1,p.2.map Prod.snd)) same
    rw [List.map_map,List.map_map] at project
    exact project
  · intro same
    rw [trace ok l,trace ok r,same]

end SoraSwap.CodeC10Events

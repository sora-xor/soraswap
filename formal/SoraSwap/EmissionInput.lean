/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExportRecord

/-! Inputs at Projection::encode after the native checks. Adaptive
encodings, text fields and digests are inputs as observed by the writer.
Keep page boundaries and native variants until projection. -/
namespace SoraSwap.EmissionInput
open StateRoot (Bytes Word)
open KeyedImage (Cell)
open KeyedCoverage (Row Capture)
open ExportRecord (Record)

structure Delivery where
  payload : Bytes
  signature : Bytes

abbrev Pages := List (List Cell)

structure Tables where
  assets : Pages
  definitions : Pages
  incarnations : Pages

inductive Consumer where
  | pending
  | registration (host : Nat) (definition : Bytes)
  | unsupported

structure Seed where
  ordinal : Nat
  consumer : Consumer

structure Trace where
  identity : Word
  seeds : List Seed

inductive Authorization where
  | anyone
  | permission (name : Bytes)
  | runtimeLifecycle

structure Grant where
  address : Bytes
  account : Bytes
  caller : Bytes
  code : Word
  revision : Nat
  entrypoint : Bytes
  authorization : Authorization

structure Checked where
  call : QuantitySource.Entry
  paths : List (List Grant)

structure Projection where
  pin : KeyedReceipt.Pin
  parent : Word
  result : Word
  deliveries : List Delivery
  events : List Bytes
  opening : Tables
  closing : Tables
  executionHeader : Word
  entries : List Trace
  checked : List Checked

def supportedSeed (s : Seed) := match s.consumer with
  | .unsupported => false
  | _ => true

def supportedGrant (g : Grant) := match g.authorization with
  | .runtimeLifecycle => false
  | _ => true

def aligned (p : Projection) :=
  decide (p.checked.length = p.deliveries.length ∧ p.entries.length = p.deliveries.length)

def supported (p : Projection) :=
  (p.entries.all fun t => t.seeds.all supportedSeed) &&
    (p.checked.all fun x => x.paths.all fun path => path.all supportedGrant)

def seed (s : Seed) : LifeClock.Seed :=
  ⟨s.ordinal,match s.consumer with
    | .registration i key => some ⟨i,key⟩
    | _ => none⟩

def trace (t : Trace) : LifeClock.Trace := ⟨t.identity.val,t.seeds.map seed⟩

def frame (g : Grant) : ExportFields.Frame :=
  ⟨g.address,g.account,g.caller,g.code,g.revision,g.entrypoint,match g.authorization with
    | .permission name => some name
    | _ => none⟩

def column (x : Checked) := x.paths.map (List.map frame)

def row (i : Nat) (d : Delivery) : Row := ⟨⟨i,d.payload,d.signature⟩,i⟩

def capture (ds : List Delivery) : Capture :=
  ⟨ds.length,ds.length,ds.mapIdx row⟩

def images (a b : Tables) : ExportFields.Tables :=
  ⟨a.assets.flatten,a.definitions.flatten,b.assets.flatten,b.definitions.flatten,
    a.incarnations.flatten,b.incarnations.flatten⟩

/-- Only use this projection on supported inputs. Unsupported observations
are rejected by the writer and by the independent reference below. -/
def document (p : Projection) : Record :=
  ⟨⟨p.pin,true,p.parent,p.result⟩,capture p.deliveries,p.events,images p.opening p.closing,
   p.checked.map Checked.call,⟨p.executionHeader,p.entries.map trace⟩,p.checked.map column⟩

def project (p : Projection) : Option Record :=
  if aligned p && supported p then some (document p) else none

theorem complete (ds : List Delivery) : KeyedCoverage.complete (capture ds) = true := by
  simp only [KeyedCoverage.complete,capture,KeyedCoverage.Capture.records,List.length_mapIdx,
    decide_eq_true_eq,List.map_map]
  refine ⟨trivial,trivial,?_,?_⟩ <;> apply List.ext_getElem <;> simp [row]

theorem position (ds : List Delivery) (i : Nat) :
    (capture ds).rows[i]? = ds[i]?.map (row i) := by
  simp [capture,List.getElem?_mapIdx]

theorem aligned_counts {p : Projection} (h : aligned p = true) :
    (document p).entries.length = p.deliveries.length ∧
    (document p).clock.traces.length = p.deliveries.length ∧
    (document p).paths.length = p.deliveries.length := by
  obtain ⟨hc,he⟩ := of_decide_eq_true h
  simp [document,hc,he]

end SoraSwap.EmissionInput

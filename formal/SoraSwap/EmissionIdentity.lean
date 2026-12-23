/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionInput

/-! Recover the native observations retained by a supported export.
Calls and grant paths share one ordered list of checked transactions.
Changing page boundaries preserves all six ordered sequences of cells. -/
namespace SoraSwap.EmissionIdentity
open EmissionInput
open ExportRecord (Record)
open ExportFields (Frame)
open KeyedCoverage (Row)

structure Same (p q : Projection) : Prop where
  pin : p.pin = q.pin
  parent : p.parent = q.parent
  result : p.result = q.result
  deliveries : p.deliveries = q.deliveries
  events : p.events = q.events
  openingAssets : p.opening.assets.flatten = q.opening.assets.flatten
  openingDefinitions : p.opening.definitions.flatten = q.opening.definitions.flatten
  openingIncarnations : p.opening.incarnations.flatten = q.opening.incarnations.flatten
  closingAssets : p.closing.assets.flatten = q.closing.assets.flatten
  closingDefinitions : p.closing.definitions.flatten = q.closing.definitions.flatten
  closingIncarnations : p.closing.incarnations.flatten = q.closing.incarnations.flatten
  executionHeader : p.executionHeader = q.executionHeader
  entries : p.entries = q.entries
  checked : p.checked = q.checked

def delivery (r : Row) : Delivery := ⟨r.transaction.payload,r.transaction.signature⟩

theorem deliveries (ds : List Delivery) : (capture ds).rows.map delivery = ds := by
  apply List.ext_getElem
  · simp [capture]
  · intro i h k
    simp [capture,row,delivery]

def recoverSeed (s : LifeClock.Seed) : Seed :=
  ⟨s.ordinal,match s.registration with
    | none => .pending
    | some site => .registration site.host site.key⟩

theorem consumer (s : Seed) (ok : supportedSeed s = true) : recoverSeed (seed s) = s := by
  obtain ⟨i,action⟩ := s
  cases action <;> first | rfl | contradiction

theorem seeds (ss : List Seed) (ok : ss.all supportedSeed = true) :
    (ss.map seed).map recoverSeed = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.map_cons,consumer s head,ih tail]

def recoverTrace (t : LifeClock.Trace) : Option Trace :=
  if h : t.identity.length = 32 then some ⟨⟨t.identity,h⟩,t.seeds.map recoverSeed⟩
  else none

theorem clock (t : Trace) (ok : t.seeds.all supportedSeed = true) :
    recoverTrace (trace t) = some t := by
  simp [recoverTrace,trace,t.identity.property,seeds _ ok]

theorem traces (ts : List Trace) (ok : (ts.all fun t => t.seeds.all supportedSeed) = true) :
    (ts.map trace).mapM recoverTrace = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.mapM_cons,clock t head,ih tail]
    rfl

def grant (f : Frame) : Grant :=
  ⟨f.address,f.subject,f.caller,f.code,f.revision,f.entry,match f.permission with
    | none => .anyone
    | some name => .permission name⟩

theorem authorization (g : Grant) (ok : supportedGrant g = true) : grant (frame g) = g := by
  obtain ⟨_,_,_,_,_,_,rule⟩ := g
  cases rule <;> first | rfl | contradiction

theorem path (gs : List Grant) (ok : gs.all supportedGrant = true) :
    (gs.map frame).map grant = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.map_cons,authorization g head,ih tail]

def join (call : QuantitySource.Entry) (paths : List (List Frame)) : Checked :=
  ⟨call,paths.map (List.map grant)⟩

theorem transaction (x : Checked)
    (ok : (x.paths.all fun gs => gs.all supportedGrant) = true) :
    join x.call (column x) = x := by
  obtain ⟨call,paths⟩ := x
  unfold join column
  simp only [Checked.mk.injEq,true_and]
  induction paths with
  | nil => rfl
  | cons gs paths ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.map_cons,path gs head,ih tail]

theorem checked (xs : List Checked)
    (ok : (xs.all fun x => x.paths.all fun gs => gs.all supportedGrant) = true) :
    (xs.map Checked.call).zipWith join (xs.map column) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,transaction x head,ih tail]

variable {p q : Projection} {r : Record}

theorem Same.document_eq (same : Same p q) : document p = document q := by
  unfold document images
  rw [same.pin,same.parent,same.result,same.deliveries,same.events,same.openingAssets,
    same.openingDefinitions,same.openingIncarnations,same.closingAssets,same.closingDefinitions,
    same.closingIncarnations,same.executionHeader,same.entries,same.checked]

theorem unique (hp : supported p = true) (hq : supported q = true) :
    document p = document q ↔ Same p q := by
  refine ⟨?_,Same.document_eq⟩
  intro eq
  obtain ⟨ps,pg⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨qs,qg⟩ := Bool.and_eq_true_iff.mp hq
  unfold document at eq
  obtain ⟨cut,ds,events,tables,calls,cl,paths⟩ := Record.mk.inj eq
  obtain ⟨pin,_,parent,result⟩ := KeyedReceipt.Cut.mk.inj cut
  obtain ⟨header,ts⟩ := LifeClock.Capture.mk.inj cl
  unfold images at tables
  obtain ⟨a,b,c,d,e,f⟩ := ExportFields.Tables.mk.inj tables
  refine ⟨pin,parent,result,?_,events,a,b,e,c,d,f,header,?_,?_⟩
  · rw [← deliveries p.deliveries,ds,deliveries]
  · apply Option.some.inj
    rw [← traces _ ps,← traces _ qs,ts]
  · rw [← checked _ pg,calls,paths,checked _ qg]

theorem wire (hp : supported p = true) (hq : supported q = true) :
    ExportRecord.write (document p) = ExportRecord.write (document q) ↔ Same p q := by
  exact ExportRecord.unique.trans (unique hp hq)

theorem success : project p = some r ↔
    aligned p = true ∧ supported p = true ∧ document p = r := by
  unfold project
  split
  · rename_i yes
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    simp only [Option.some.injEq,a,b,true_and]
  · rename_i no
    exact ⟨by intro h; contradiction,fun h => False.elim
      (no (Bool.and_eq_true_iff.mpr ⟨h.1,h.2.1⟩))⟩

theorem projected (a : project p = some r) (b : project q = some r) : Same p q := by
  obtain ⟨_,hp,left⟩ := success.mp a
  obtain ⟨_,hq,right⟩ := success.mp b
  exact (unique hp hq).mp (left.trans right.symm)

theorem Same.project_eq (same : Same p q) : project p = project q := by
  unfold project aligned supported
  rw [same.deliveries,same.checked,same.entries,same.document_eq]

theorem repaginate (p : Projection) (opening closing : Tables)
    (a : p.opening.assets.flatten = opening.assets.flatten)
    (b : p.opening.definitions.flatten = opening.definitions.flatten)
    (c : p.opening.incarnations.flatten = opening.incarnations.flatten)
    (d : p.closing.assets.flatten = closing.assets.flatten)
    (e : p.closing.definitions.flatten = closing.definitions.flatten)
    (f : p.closing.incarnations.flatten = closing.incarnations.flatten) :
    project p = project {p with opening,closing} := by
  exact Same.project_eq ⟨rfl,rfl,rfl,rfl,rfl,a,b,c,d,e,f,rfl,rfl,rfl⟩

end SoraSwap.EmissionIdentity

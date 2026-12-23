/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReceiptSelection
import SoraSwap.EmissionSource

/-! Connect checked receipts to D7 calls and the bytes signed by the
reader. Authenticity of the verified block, native API, archive, events
and observations is separate from the executable selection checks. -/
namespace SoraSwap.ReceiptSource
open StateRoot (Bytes)
open ReceiptSelection (Block Committed Verifier Complete Verified authenticate)
open EmissionInput (Projection Checked Delivery capture document)
open EmissionSource (cut Written History Channel)
open ExportProof (Observation)
open ExportGate (Envelope)

structure Batch where
  block : Block
  records : List Committed

def identity (x : Checked) := x.call.identity

/-- D7 compares each execution call hash in order, including calls
without statements. The native reader requires a representable count. -/
def check (v : Verifier) (m : Batch) (p : Projection) :=
  (authenticate v m.block p.pin m.records p.deliveries).isSome &&
  decide (m.block.cut.parent = p.parent ∧ m.block.cut.result = p.result ∧
    m.records.length < 2^32 ∧ p.checked.map identity = m.records.map Committed.identity ∧
    (m.records.map Committed.identity).Nodup)

structure Selected (v : Verifier) (m : Batch) (p : Projection) : Prop where
  complete : Complete v m.block p.pin m.records p.deliveries
  same : m.block.cut = cut p
  width : m.records.length < 2^32
  hashes : p.checked.map identity = m.records.map Committed.identity
  distinct : (m.records.map Committed.identity).Nodup

variable {v : Verifier} {m : Batch} {p : Projection} {i j : Nat} {x : Checked}
  {r : Committed} {d : Delivery}

theorem exact : check v m p = true ↔ Selected v m p := by
  simp only [check,Bool.and_eq_true,Option.isSome_iff_exists,ReceiptSelection.exact,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,h,_⟩,parent,result,width,hashes,unique⟩
    refine ⟨h,?_,width,hashes,unique⟩
    change m.block.cut = ⟨p.pin,true,p.parent,p.result⟩
    rw [← h.pinned,← h.global,← parent,← result]
  · intro h
    exact ⟨⟨_,h.complete,rfl⟩,by rw [h.same]; rfl,by rw [h.same]; rfl,
      h.width,h.hashes,h.distinct⟩

theorem size (s : Selected v m p) : p.checked.length = m.records.length := by
  simpa using congrArg List.length s.hashes

theorem transport (s : Selected v m p) :
    ReceiptShape.check (capture p.deliveries) = true :=
  (ReceiptShape.projected _).mpr ⟨s.complete.records ▸ s.width,s.complete.distinct⟩

theorem join (s : Selected v m p) (tx : m.records[i]? = some r)
    (row : p.checked[i]? = some x) : x.call.identity = r.identity := by
  have h := congrArg (fun l => l[i]?) s.hashes
  simpa only [List.getElem?_map,tx,row,Option.map_some,Option.some.injEq,identity] using h

/-- The positions of both the original payload and the execution call
hash are unique in this complete capture. -/
structure Match (v : Verifier) (m : Batch) (p : Projection) (i : Nat)
    (x : Checked) (d : Delivery) (r : Committed) : Prop where
  record : m.records[i]? = some r
  delivery : p.deliveries[i]? = some d
  original : Verified v m.block r d i
  call : x.call.identity = r.identity
  onlyPayload : ∀ j other, p.deliveries[j]? = some other → d.payload = other.payload → i = j
  onlyHash : ∀ j other, m.records[j]? = some other → x.call.identity = other.identity → i = j

theorem atCall (s : Selected v m p) (row : p.checked[i]? = some x) :
    ∃ tx original, Match v m p i x tx original := by
  have ri : i < m.records.length := by
    rw [← size s]
    exact (List.getElem?_eq_some_iff.mp row).choose
  have di : i < p.deliveries.length := s.complete.records ▸ ri
  have tx := List.getElem?_eq_getElem ri
  have dy := List.getElem?_eq_getElem di
  have eq := join s tx row
  refine ⟨_,_,tx,dy,s.complete.atRow _ _ _ tx dy,eq,?_,?_⟩
  · intro j other hit same
    apply s.complete.distinct.eq_of_getElem?_eq (by simpa using di)
    rw [List.getElem?_map,List.getElem?_map,dy,hit,Option.map_some,Option.map_some,same]
  · intro j other hit same
    apply s.distinct.eq_of_getElem?_eq (by simpa using ri)
    rw [List.getElem?_map,List.getElem?_map,tx,hit,Option.map_some,Option.map_some,← eq,same]

theorem atPosition (s : Selected v m p) :
    (i < m.block.inputs ∨ i < m.block.outputs) ↔
      ∃ row tx original, p.checked[i]? = some row ∧ Match v m p i row tx original := by
  rw [s.complete.inputs,s.complete.outputs,or_self,← s.complete.records,← size s]
  constructor
  · intro hi
    obtain ⟨tx,y,h⟩ := atCall s (List.getElem?_eq_getElem hi)
    exact ⟨_,tx,y,List.getElem?_eq_getElem hi,h⟩
  · rintro ⟨_,_,_,hit,_⟩
    exact (List.getElem?_eq_some_iff.mp hit).choose

/-- External facts remain explicit. A callback returning true in an
example supplies no evidence for these predicates on a real block. -/
structure Backend where
  verifier : Verifier
  certified : Block → Prop
  events : EventProjection.Emitted
  archive : KeyedReceipt.Cut → KeyedCoverage.Capture → List QuantitySource.Entry → Prop

def authority (a : Backend) : QuantityCoverage.Authority where
  counts c n k := ∃ b, a.certified b ∧ b.cut = c ∧ b.inputs = n ∧ b.outputs = k
  success c n k payload signature := ∃ b r, a.certified b ∧ b.cut = c ∧
    Verified a.verifier b r ⟨payload,signature⟩ n ∧ r.output = k
  emitted := a.events
  archive := a.archive
  owns c i payload signature y := ∃ b r, a.certified b ∧ b.cut = c ∧
    Verified a.verifier b r ⟨payload,signature⟩ i ∧ y.identity = r.identity

structure Acquired (a : Backend) (seen : Observation) (m : Batch) (p : Projection) : Prop where
  certified : a.certified m.block
  checked : check a.verifier m p = true
  events : a.events m.block.cut p.events
  archive : a.archive m.block.cut (capture p.deliveries) (p.checked.map Checked.call)
  traces : seen m.block.cut (document p).clock (document p).paths

variable {a : Backend} {seen : Observation} {key : SigningBoundary.Seed} {e : Envelope}

theorem history (h : Acquired a seen m p) : History (authority a) seen p := by
  have s := exact.mp h.checked
  refine ⟨⟨_,h.certified,s.same,s.complete.inputs,s.complete.outputs⟩,?_,
    s.same ▸ h.events,s.same ▸ h.archive,?_,s.same ▸ h.traces⟩
  · intro k y hit
    obtain ⟨tx,_,proof⟩ := ReceiptSelection.position s.complete hit
    exact ⟨_,tx,h.certified,s.same,proof,proof.output⟩
  · intro k y z hit row
    obtain ⟨tx,atRecord,proof⟩ := ReceiptSelection.position s.complete hit
    exact ⟨_,tx,h.certified,s.same,proof,join s atRecord row⟩

structure Log (a : Backend) (seen : Observation) (key : SigningBoundary.Seed) (e : Envelope) where
  issued : Envelope → Batch → Projection → Prop
  custody : EdDelivery.Evidence key e.wire e.signature → ∃ m p, issued e m p
  writer : ∀ item m p, issued item m p → Written p item
  source : ∀ item m p, issued item m p → Acquired a seen m p

def channel (log : Log a seen key e) : Channel (authority a) seen key e where
  issued item x := ∃ batch, log.issued item batch x
  custody signed := by
    obtain ⟨batch,x,record⟩ := log.custody signed
    exact ⟨x,batch,record⟩
  writer item x issued := by
    obtain ⟨batch,h⟩ := issued
    exact log.writer item batch x h
  acquired item x issued := by
    obtain ⟨batch,h⟩ := issued
    exact history (log.source item batch x h)

end SoraSwap.ReceiptSource

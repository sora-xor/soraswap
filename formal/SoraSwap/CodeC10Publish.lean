/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePublish
import SoraSwap.CodeC10Literals

/-!
The final publication shuffles before direct asset syscalls. The decoder
interprets each fetched instruction, logging the incoming r10 for each
successful INPUT_PUBLISH_TLV. Its result pointer may depend on the
publication number. No assumption is made about earlier argument selection.
-/
namespace SoraSwap.CodeC10Publish
open CodeImage (File text)
open CodeFlow (fetch)
open CodeC10Control (instruction)
open CodePublish (Primitives State put inputs frame Direct)
open CodeHeader (part)
open CodeC10Literals (Within kind start finish data payload)
open CodePassage (previous)

def sequence (id : Nat) : List Nat :=
  if id = 0x2c then
    [0x600000e0,0x207a8000,0x2052c000,0x600000e0,0x205a8000,0x20530000,
     0x600000e0,0x20628000,0x20534000,0x600000e0,0x206a8000,0x20538000,
     0x600000e0,0x20728000,0x2053c000]
  else if id = 0x22 ∨ id = 0x23 then
    [0x600000e0,0x206a8000,0x2052c000,0x600000e0,0x205a8000,0x20530000,
     0x600000e0,0x20628000,0x20534000]
  else if id = 0x20 then
    [0x34200045,0x2018001d,0x20100001,0x20524000,0x600000e0,0x207a8000,
     0x2055c000,0x600000e0,0x20728000,0x2053c000,0x20590000,0x2060c000,0x20688000]
  else []

def width (id : Nat) := (sequence id).length

def words (f : File) (pc id : Nat) :=
  (previous pc (width id)).reverse.map (fetch (text f))

/-- Slot 69 is a Blob (tag 6, version 1, big-endian length 4) with
    ASCII payload SALE followed by its marked BLAKE2b-256 digest. -/
def Sale (f : File) :=
  Within f 69 ∧ kind f 69 = 0 ∧ finish f 69 = start f 69 + 43 ∧
    part f.raw (start f 69) 7 = 0x04000000010600 ∧
    payload f 69 = [83,65,76,69] ∧
    part f.raw (data f 69 + 4) 32 = NoritoChecksum.read (PayloadHash.signing [83,65,76,69])

instance (f : File) : Decidable (Sale f) := by unfold Sale; infer_instance

def check (f : File) (pc id : Nat) : Bool :=
  decide (Direct id ∧ width id ≤ pc ∧ pc < (text f).size ∧
    fetch (text f) pc = 0x60000000 + id ∧ words f pc id = sequence id ∧ (id = 0x20 → Sale f))

variable {α : Type} {id pc : Nat} {f : File}

/-- The proof executes only the successful publication path. In the C10
registration setup the SALE pointer is in literal slot 69. -/
def step (p : Primitives α) (s : State α) (w : Nat) : Option (State α) := do
  match ← CodeC10Word.decode w with
  | .syscall 0xe0 =>
    let v := s.reg 10
    return {put s 10 (p.publish s.log.length v) with log := s.log ++ [v]}
  | .literal 0x34 d i =>
    guard (0 < d ∧ d < 31)
    return put s d (p.literal i)
  | .immediate 0x20 d x y =>
    guard (0 < d ∧ d < 31)
    if x = 0 ∧ 0 ≤ y then return put s d (p.number y.toNat)
    guard (y = 0)
    return put s d (s.reg x)
  | _ => none

def run (p : Primitives α) (r : Nat → α) (ws : List Nat) : Option (State α) :=
  ws.foldlM (step p) ⟨r,[]⟩

/-- Registration publishes only the asset and domain. The other three
    words are the SALE pointer, fractional scale 28 encoded as 29, and Once. -/
def expected (id : Nat) (p : Primitives α) (r : Nat → α) :=
  if id = 0x20 then
    [p.publish 0 (r 9),p.literal 69,p.number 29,p.number 1,p.publish 1 (r 23)]
  else if id = 0x22 ∨ id = 0x23 then
    [p.publish 0 (r 10),p.publish 1 (r 11),p.publish 2 (r 12)]
  else
    [p.publish 0 (r 10),p.publish 1 (r 11),p.publish 2 (r 12),p.publish 3 (r 13),p.publish 4 (r 14)]

theorem simulation (ok : Direct id) (p : Primitives α) (r : Nat → α) :
    (run p r (sequence id)).map (fun s => (s.log,frame id s.reg)) =
      some (inputs id r,expected id p r) := by
  rcases ok with rfl | rfl | rfl | rfl <;> rfl

/-- The intended arguments before any pointer translation. -/
def original (id : Nat) (p : Primitives α) (r : Nat → α) :=
  if id = 0x20 then [r 9,p.literal 69,p.number 29,p.number 1,r 23] else frame id r

theorem preserved {β : Type} (ok : Direct id) (p : Primitives α) (r : Nat → α) (view : α → β)
    (keep : ∀ i v, (inputs id r)[i]? = some v → view (p.publish i v) = view v) :
    (expected id p r).map view = (original id p r).map view := by
  rcases ok with rfl | rfl | rfl | rfl <;> simp [expected,original,frame]
  all_goals repeat' first | apply And.intro | exact keep _ _ rfl

structure Delivered (id : Nat) (p : Primitives α) (r : Nat → α) (s : State α) : Prop where
  order : s.log = inputs id r
  registers : frame id s.reg = expected id p r
  preserves : ∀ (β : Type) (view : α → β),
    (∀ i v, s.log[i]? = some v → view (p.publish i v) = view v) →
    (frame id s.reg).map view = (original id p r).map view

structure Verified (f : File) (pc id : Nat) : Prop where
  service : Direct id
  bounds : width id ≤ pc ∧ pc < (text f).size
  host : instruction (text f) pc = .host id
  raw : part f.raw (f.offset + pc*4) 4 = 0x60000000 + id
  setup : words f pc id = sequence id
  registration : id = 0x20 → Sale f
  execute : ∀ (α : Type) (p : Primitives α) (r : Nat → α),
    ∃ s, run p r (words f pc id) = some s ∧ Delivered id p r s

theorem verified (h : check f pc id = true) : Verified f pc id := by
  obtain ⟨direct,lo,hi,raw,code,sale⟩ := of_decide_eq_true h
  refine ⟨direct,⟨lo,hi⟩,?_,(CodeImage.fetch_eq f pc).symm.trans raw,code,sale,?_⟩
  · rw [instruction,raw]
    rcases direct with rfl | rfl | rfl | rfl <;> rfl
  · intro α p r
    rw [code]
    obtain ⟨s,runS,eq⟩ := Option.map_eq_some_iff.mp (simulation direct p r)
    obtain ⟨log,regs⟩ := Prod.mk.inj eq
    refine ⟨s,runS,log,regs,?_⟩
    rw [log,regs]
    exact fun _ view keep => preserved direct p r view keep

end SoraSwap.CodeC10Publish

/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinding
import SoraSwap.CodePassage

/-!
The final publication shuffles before direct asset syscalls. The decoder
interprets each fetched instruction, logging the incoming r10 for each
successful INPUT_PUBLISH_TLV. Its result pointer may depend on the
publication number. No assumption is made about earlier argument selection.
-/
namespace SoraSwap.CodePublish
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeHeader (part)
open CodeBinding (Within kind start finish data payload)
open CodePassage (previous)

def sequence (id : Nat) : List Nat :=
  if id = 0x2c then
    [0x600000e0,0x200f0a00,0x200a0b00,0x600000e0,0x200b0a00,0x200a0c00,
     0x600000e0,0x200c0a00,0x200a0d00,0x600000e0,0x200d0a00,0x200a0e00,
     0x600000e0,0x200e0a00,0x200a0f00]
  else if id = 0x22 ∨ id = 0x23 then
    [0x600000e0,0x200d0a00,0x200a0b00,0x600000e0,0x200b0a00,0x200a0c00,
     0x600000e0,0x200c0a00,0x200a0d00]
  else if id = 0x20 then
    [0x34040063,0x2003001d,0x20020001,0x200a0900,0x600000e0,0x200f0a00,
     0x200a1700,0x600000e0,0x200e0a00,0x200a0f00,0x200b0400,0x200c0300,0x200d0200]
  else []

def width (id : Nat) := (sequence id).length

def words (f : File) (pc id : Nat) :=
  (previous pc (width id)).reverse.map (fetch (text f))

/-- Slot 99 is a Blob (tag 6, version 1, big-endian length 4) with
    ASCII payload SALE followed by its marked BLAKE2b-256 digest. -/
def Sale (f : File) :=
  Within f 99 ∧ kind f 99 = 0 ∧ finish f 99 = start f 99 + 43 ∧
    part f.raw (start f 99) 7 = 0x04000000010600 ∧
    payload f 99 = [83,65,76,69] ∧
    part f.raw (data f 99 + 4) 32 = NoritoChecksum.read (PayloadHash.signing [83,65,76,69])

instance (f : File) : Decidable (Sale f) := by unfold Sale; infer_instance

def Direct (id : Nat) := id = 0x2c ∨ id = 0x22 ∨ id = 0x23 ∨ id = 0x20

instance (id : Nat) : Decidable (Direct id) := by unfold Direct; infer_instance

def check (f : File) (pc id : Nat) : Bool :=
  decide (Direct id ∧ width id ≤ pc ∧ pc < (text f).size ∧
    fetch (text f) pc = 0x60000000 + id ∧ words f pc id = sequence id ∧ (id = 0x20 → Sale f))

variable {α : Type} {id pc : Nat} {f : File}

structure Primitives (α : Type) where
  number : Nat → α
  literal : Nat → α
  publish : Nat → α → α

structure State (α : Type) where
  reg : Nat → α
  log : List α

def put (s : State α) (i : Nat) (v : α) : State α :=
  {s with reg := fun j => if i = j then v else s.reg j}

/-- The accepted setup subset consists of TLV publication, LOADLIT,
    and ADDI with either a zero source or a zero immediate. -/
def step (p : Primitives α) (s : State α) (w : Nat) : Option (State α) := do
  if w == 0x600000e0 then
    let v := s.reg 10
    return {put s 10 (p.publish s.log.length v) with log := s.log ++ [v]}
  let d := (w >>> 16) % 256
  let x := (w >>> 8) % 256
  let y := w % 256
  guard (0 < d ∧ d < 32)
  if w >>> 24 == 0x34 then return put s d (p.literal (w % 65536))
  guard (w >>> 24 = 0x20 ∧ x < 32)
  if x == 0 && y < 128 then return put s d (p.number y)
  guard (y = 0)
  return put s d (s.reg x)

def run (p : Primitives α) (r : Nat → α) (ws : List Nat) : Option (State α) :=
  ws.foldlM (step p) ⟨r,[]⟩

def frame (id : Nat) (r : Nat → α) :=
  if id = 0x22 ∨ id = 0x23 then [r 10,r 11,r 12] else [r 10,r 11,r 12,r 13,r 14]

def inputs (id : Nat) (r : Nat → α) :=
  if id = 0x20 then [r 9,r 23] else frame id r

/-- Registration publishes only the asset and domain. The other three
    words are the SALE pointer, fractional scale 28 encoded as 29, and Once. -/
def expected (id : Nat) (p : Primitives α) (r : Nat → α) :=
  if id = 0x20 then
    [p.publish 0 (r 9),p.literal 99,p.number 29,p.number 1,p.publish 1 (r 23)]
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
  if id = 0x20 then [r 9,p.literal 99,p.number 29,p.number 1,r 23] else frame id r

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

end SoraSwap.CodePublish

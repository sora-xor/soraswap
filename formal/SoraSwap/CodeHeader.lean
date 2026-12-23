/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
Decode the entry table and executable boundary from the bytes of an
IVM baseline V1 image. The integer alone loses trailing zeros, so a
header carries its exact width. No function names, row offsets or
program counters are supplied separately by the certificate writer.
-/
namespace SoraSwap.CodeHeader

structure Header where
  size : Nat
  raw : Nat

def bytes (h : Header) := h.size
def value (h : Header) := h.raw

/-- Read a fixed-width little-endian slice. Callers bound both endpoints. -/
def part (v pos width : Nat) : Nat :=
  (v >>> (8 * pos)) % (1 <<< (8 * width))

def abi : Nat := 0x23369653c5c151ddb3fd7eb4ef6fe52ae63aa170862aae117bb841b29917fc9e

/-- NRT0, version, EmbeddedContractInterfaceV1 schema, no compression. -/
def frame : Nat := 0x00872340a7dedab2cbd9687d1914c4784200003054524e

/-- Field lengths in an image of at most 1 MiB require up to three
    ULEB128 bytes. Require the shortest form and the entire payload. -/
def next (s : Header) : Option (Header × Header) := do
  let x := s.raw % 256
  let y := (s.raw >>> 8) % 256
  let z := (s.raw >>> 16) % 256
  let (width, n) ←
    if x < 128 then some (1,x)
    else if y < 128 then
      if y = 0 then none else some (2,x - 128 + 128 * y)
    else if z = 0 ∨ z ≥ 128 then none
    else some (3,x - 128 + 128 * (y - 128) + 16384 * z)
  guard (n > 0 ∧ width + n ≤ s.size)
  return (⟨n,part s.raw width n⟩,⟨s.size - (width + n),s.raw >>> (8 * (width + n))⟩)

def skip : Nat → Header → Option Header
  | 0, s => some s
  | n+1, s => do
    let (_,s) ← next s
    skip n s

def alpha (x : Nat) := (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122) || x == 95

def chars : Nat → Nat → Option (List Char)
  | 0, _ => some []
  | n+1, v => do
    let c := v % 256
    guard (alpha c || (48 ≤ c && c ≤ 57))
    return Char.ofNat c :: (← chars n (v >>> 8))

/-- EmbeddedEntrypointDescriptor has 13 fields. The first contains a
    compact string. The last contains the byte PC relative to the code. -/
def entry (row : Header) : Option (String × Nat) := do
  let (first,rest) ← next row
  let (name,tail) ← next first
  guard (tail.size == 0 && alpha (name.raw % 256))
  let id ← chars name.size name.raw
  let (last,empty) ← next (← skip 11 rest)
  guard (empty.size == 0 && last.size == 8 && last.raw % 4 == 0)
  return (String.ofList id,last.raw)

def rows : Nat → Header → Option (List (String × Nat))
  | 0, s => if s.size = 0 then some [] else none
  | n+1, s => do
    let (row,rest) ← next s
    return (← entry row) :: (← rows n rest)

/-- EmbeddedContractInterfaceV1 has 14 compact fields. Check the repeated
    ABI and features, then open the ninth field as a counted vector. -/
def methods (body : Header) : Option (List (String × Nat)) := do
  let (hash,rest) ← next (← skip 2 body)
  let (features,rest) ← next rest
  guard (hash.size == 32 && hash.raw == abi && features.size == 8 && features.raw == 0)
  let (vector,rest) ← next (← skip 4 rest)
  guard ((← skip 5 rest).size == 0 && vector.size ≥ 8)
  let count := part vector.raw 0 8
  guard (0 < count ∧ count ≤ vector.size - 8)
  rows count ⟨vector.size - 8,vector.raw >>> 64⟩

/-- All offsets in the literal directory are relative to the LTLB marker.
    The high byte gives the kind. The first target must be the byte after
    the descriptors, and the last entry ends before alignment padding.
    A pointer envelope has a two-byte type, version, big-endian payload
    length, payload and 32-byte hash. -/
def literals (v stop : Nat) : Nat → Nat → Nat → Bool
  | 0, _, expected => expected == stop
  | n+1, pos, expected =>
    let start := part v pos 7
    let kind := part v (pos + 7) 1
    let bound := if n = 0 then stop else part v (pos + 8) 7
    start == expected && start < bound && bound ≤ stop &&
      (if kind = 1 then bound == start + 8 else
        kind == 0 && start + 39 ≤ bound && part v (start + 2) 1 == 1 &&
          start + 39 + (part v (start + 3) 1 <<< 24) + (part v (start + 4) 1 <<< 16) +
            (part v (start + 5) 1 <<< 8) + part v (start + 6) 1 == bound) &&
      literals v stop n (pos + 8) bound

/-- Bound all variable offsets before using them. Verify the LTLB count,
    payload extent and exact alignment relative to the 49-byte header.
    Literal contents and the CNTR checksum are opaque in this projection. -/
def decode (h : Header) : Option (List (String × Nat)) := do
  guard (97 ≤ h.size ∧ h.size ≤ 49 + 1048576)
  let v := h.raw
  guard (v >>> (8 * h.size) == 0)
  guard (part v 0 8 == 0x00000101004d5649 && part v 16 1 == 1 && part v 17 32 == abi)
  guard (part v 49 4 == 0x52544e43 && part v 57 23 == frame && part v 96 1 == 2)
  let len := part v 80 8
  let directory := 97 + len
  guard (part v 53 4 == 40 + len && directory + 16 ≤ h.size)
  guard (part v directory 4 == 0x424c544c)
  let count := part v (directory + 4) 4
  let pad := part v (directory + 8) 4
  let size := part v (directory + 12) 4
  guard (0 < count ∧ count ≤ 65536 ∧ pad ≤ 3)
  let stop := directory + 16 + 8 * count + size
  guard (stop + pad == h.size && (h.size - 49) % 4 == 0 && part v stop pad == 0)
  guard (literals (v >>> (8 * directory)) (stop - directory) count 16 (16 + 8 * count))
  methods ⟨len,part v 97 len⟩

def entries (h : Header) : List (String × Nat) := (decode h).getD []

def check (h : Header) : Bool :=
  let xs := entries h
  !xs.isEmpty && decide (xs.map Prod.fst).Nodup && decide (xs.map Prod.snd).Nodup

theorem checked {h : Header} (ok : check h = true) :
    decode h = some (entries h) ∧ entries h ≠ [] ∧
    ((entries h).map Prod.fst).Nodup ∧ ((entries h).map Prod.snd).Nodup := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨?_,?_,ok.1.2,ok.2⟩
  · cases r : decode h with
    | none => simp [entries,r] at ok
    | some xs => simp [entries,r]
  · intro empty
    simp [empty] at ok

end SoraSwap.CodeHeader

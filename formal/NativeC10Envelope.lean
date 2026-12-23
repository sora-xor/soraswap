/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Values
import SoraSwap.CodeC10Header

/-!
The canonical uncompressed Norito ManifestSignaturePayloadC10V1.
All fourteen bare field encodings are retained. Provenance is outside
the payload. A bounded parse requires exact flags, schema, checksum,
length, framing and exhaustion, independent of the projection below.
-/
namespace SoraSwap.NativeC10Envelope
open NoritoChecksum (Bytes field little)
open NativeC10Compact (Fits fields sizeOK)

def schema : Bytes :=
  [0xeb,0x2f,0x30,0x86,0x91,0x7c,0x1c,0xf4,0x31,0x3d,0x38,0xb3,0x5b,0xc2,0x32,0x3d]

def update (r : Nat) (b : UInt8) :=
  let x := r ^^^ b.toNat
  CodeHeader.part CodeC10Header.residues (8*(x % 256)) 8 ^^^ (x >>> 8)

theorem computed (bs : Bytes) (r : NoritoChecksum.W) :
    bs.foldl update r.toNat = (bs.foldl NoritoChecksum.step r).toNat := by
  induction bs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have eq : update r.toNat b = (NoritoChecksum.step r b).toNat := by
      rw [NoritoChecksum.step,← CodeC10Header.update,BitVec.toNat_xor,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide : 256 < 2^64))]
      rfl
    rw [List.foldl_cons,List.foldl_cons,eq,ih]

def checksum (bs : Bytes) :=
  little 8 (bs.foldl update NoritoChecksum.mask.toNat ^^^ NoritoChecksum.mask.toNat)

theorem crc (bs : Bytes) : checksum bs = field bs := by
  rw [checksum,computed,field,NoritoChecksum.crc,BitVec.toNat_xor]

def header (data : Bytes) : Bytes :=
  [0x4e,0x52,0x54,0x30,0,0] ++ schema ++ [0] ++ little 8 data.length ++ checksum data ++ [2]

structure Slots where
  name : Bytes
  code : Bytes
  abi : Bytes
  compiler : Bytes
  features : Bytes
  hints : Bytes
  permissions : Bytes
  events : Bytes
  entries : Bytes
  states : Bytes
  errors : Bytes
  enums : Bytes
  messages : Bytes
  translations : Bytes
  deriving DecidableEq

def slots (s : Slots) := [s.name,s.code,s.abi,s.compiler,s.features,s.hints,s.permissions,
  s.events,s.entries,s.states,s.errors,s.enums,s.messages,s.translations]

def collect : List Bytes → Option Slots
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n] => some ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
  | _ => none

def frame (s : Slots) :=
  let data := fields (slots s)
  header data ++ data

def extract (raw : Bytes) : Option Slots := do
  let data := raw.drop 40
  guard (sizeOK data ∧ raw.take 40 = header data)
  let xs ← NativeC10Compact.parse 14 data
  collect xs

def parse (limit : Nat) (raw : Bytes) := if raw.length ≤ limit then extract raw else none

structure Canonical (limit : Nat) (raw : Bytes) (s : Slots) : Prop where
  admitted : raw.length ≤ limit
  payload : sizeOK (fields (slots s))
  lengths : Fits (slots s)
  exactBytes : raw = frame s

variable {raw : Bytes} {s t : Slots} {limit : Nat} {xs : List Bytes}

theorem width (bs : Bytes) : (header bs).length = 40 := by
  simp only [header,List.length_append,NoritoChecksum.length,crc,NoritoChecksum.field_size]
  rfl

theorem ordered : collect xs = some s ↔ xs = slots s := by
  constructor
  · unfold collect
    split
    · intro eq
      cases Option.some.inj eq
      rfl
    · simp
  · rintro rfl
    rfl

theorem exact : parse limit raw = some s ↔ Canonical limit raw s := by
  unfold parse
  constructor
  · split
    · rename_i bound
      intro hit
      unfold extract at hit
      simp only [guard,Option.bind_eq_bind] at hit
      split at hit
      · rename_i check
        simp only [Option.pure_def,Option.bind_some,Option.bind_eq_some_iff,ordered] at hit
        obtain ⟨_,found,rfl⟩ := hit
        obtain ⟨_,fits,data⟩ := NativeC10Compact.exact.mp found
        exact ⟨bound,by rw [data]; exact check.1,fits,
          by rw [frame,data,← check.2,List.take_append_drop]⟩
      · contradiction
    · simp
  · rintro ⟨bound,ok,fits,eq⟩
    rw [ite_eq_left bound,eq]
    have parsed : NativeC10Compact.parse 14 (fields (slots s)) = some (slots s) :=
      NativeC10Compact.exact.mpr ⟨rfl,fits,rfl⟩
    simp only [extract,frame,List.take_left' (width _),List.drop_left' (width _),ok,
      and_self,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,parsed]
    rfl

theorem unique (one : Canonical limit raw s) (two : Canonical limit raw t) : s = t :=
  Option.some.inj ((exact.mpr one).symm.trans (exact.mpr two))

theorem integrity (ok : Canonical limit raw s) :
    raw.take 40 = header (fields (slots s)) ∧ raw.drop 40 = fields (slots s) ∧
    ∃ z, NoritoChecksum.Run NoritoChecksum.mask (raw.drop 40) z ∧
      field (fields (slots s)) = little 8 (z ^^^ NoritoChecksum.mask).toNat := by
  simp only [ok.exactBytes,frame,List.take_left' (width _),List.drop_left' (width _)]
  exact ⟨trivial,trivial,NoritoChecksum.correct.mp rfl⟩

theorem changed (ok : parse limit raw = some s) (other : parse limit raw = some t)
    (diff : slots s ≠ slots t) : False :=
  diff (congrArg slots (unique (exact.mp ok) (exact.mp other)))

end SoraSwap.NativeC10Envelope

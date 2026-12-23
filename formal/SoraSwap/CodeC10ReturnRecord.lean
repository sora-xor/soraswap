/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnWire

/-! Canonical length of the compact V1 return schema and the matching
pointer-only value record. The hash and frame header are opaque here.
Their sizes are fixed. Count each pointer occurrence in schema order,
including aliases, without constructing a second copy of a large blob. -/
namespace SoraSwap.CodeC10ReturnRecord
open CodeC10ReturnWire (packed pack split separated bounds ceiling)
open CodeC10DeliverySchema (Kind schema)
open NoritoChecksum (Bytes little read)

def limit : Nat := 1048576 - 39

def schemaBody (ks : List Kind) :=
  let tuple := little 4 1 ++ CompactField.pack (little 2 ks.length)
  let fields := (if ks.length = 1 then [] else [tuple]) ++ ks.map fun k => EntrySchema.node k.code
  CompactField.pack (CompactField.vector fields)

def schemaSize (ks : List Kind) := 40 + (schemaBody ks).length

theorem descriptor (ks : List Kind) :
    schema ks = 1 :: CompactField.pack (schemaBody ks) :=
  rfl

def pointer (raw : Bytes) := little 4 2 ++ pack (little 8 raw.length ++ raw)

def frame (header hash : Bytes) (xs : List Bytes) :=
  let atoms := little 8 xs.length ++ xs.flatMap fun raw => pack (pointer raw)
  header ++ (pack hash ++ pack atoms)

def atom (n : Nat) := 4 + packed (8+n)
def tape (ns : List Nat) := (ns.map fun n => packed (atom n)).sum
def size (ns : List Nat) := 40 + packed 32 + packed (8 + tape ns)
def lower (ns : List Nat) := 40 + 32 + ns.length + ns.sum
def widths (xs : List Bytes) := xs.map List.length

def unpack (raw : Bytes) := (split (raw.drop 4)).1.drop 8

def loop : Nat → Bytes → List Bytes
  | 0,_ => []
  | n+1,s =>
    let (a,rest) := split s
    unpack a :: loop n rest

def restore (bs : Bytes) :=
  let (hash,rest) := split (bs.drop 40)
  let data := (split rest).1
  (hash,loop (read (data.take 8)) (data.drop 8))

variable {header hash : Bytes} {xs : List Bytes} {ns : List Nat}

theorem atomLength (x : Bytes) : (pointer x).length = atom x.length := by
  simp only [pointer,atom,List.length_append,NoritoChecksum.length,CodeC10ReturnWire.length]

theorem tapeLength (xs : List Bytes) :
    (xs.flatMap fun x => pack (pointer x)).length = tape (widths xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,CodeC10ReturnWire.length,atomLength]
    simp only [tape,widths,List.map_cons,List.sum_cons]

theorem length (h : header.length = 40) (d : hash.length = 32) (xs : List Bytes) :
    (frame header hash xs).length = size (widths xs) := by
  simp only [frame,List.length_append,CodeC10ReturnWire.length,h,d,NoritoChecksum.length,
    tapeLength,size,Nat.add_assoc]

theorem tapeBounds (ns : List Nat) :
    ns.sum + 14*ns.length ≤ tape ns ∧ tape ns ≤ ns.sum + 18*ns.length := by
  induction ns with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons n ns ih =>
    have added : tape (n::ns) = packed (atom n) + tape ns := by simp [tape]
    have a := bounds (8+n)
    have b := bounds (atom n)
    rw [added,List.sum_cons,List.length_cons]
    unfold atom at b ⊢
    omega

theorem necessary (ns : List Nat) : lower ns ≤ size ns := by
  have := (tapeBounds ns).1
  have := bounds (8+tape ns)
  have := bounds 32
  unfold lower size
  omega

theorem fits (ok : size ns ≤ limit) : 8 + tape ns < ceiling ∧ lower ns ≤ limit := by
  have enough := Nat.le_trans (necessary ns) ok
  have bound := bounds (8+tape ns)
  unfold size limit at ok
  unfold ceiling
  exact ⟨by omega,enough⟩

theorem unwrapped (x : Bytes) (ok : 8+x.length < ceiling) : unpack (pointer x) = x := by
  rw [unpack,pointer,List.drop_left' (NoritoChecksum.length ..)]
  have h := separated (xs := little 8 x.length ++ x) (by
    rw [List.length_append,NoritoChecksum.length]; exact ok) []
  rw [List.append_nil] at h
  rw [h]
  exact List.drop_left' (NoritoChecksum.length ..)

theorem occurrences (ok : tape (widths xs) < ceiling) :
    loop xs.length (xs.flatMap fun x => pack (pointer x)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have less : packed (atom x.length) + tape (widths xs) < ceiling := by
      simpa [tape,widths] using ok
    have one := bounds (atom x.length)
    have two := bounds (8+x.length)
    have atomOK : (pointer x).length < ceiling := by rw [atomLength]; omega
    have live : 8+x.length < ceiling := by unfold atom at one less; omega
    rw [List.length_cons,List.flatMap_cons,loop,separated atomOK]
    simp only [unwrapped x live,ih (by omega)]

theorem restored (h : header.length = 40) (d : hash.length = 32)
    (ok : size (widths xs) ≤ limit) : restore (frame header hash xs) = (hash,xs) := by
  obtain ⟨cap,low⟩ := fits ok
  have small : xs.length < 256^8 := by
    simp only [lower,widths,List.length_map,limit] at low
    omega
  let body := little 8 xs.length ++ xs.flatMap fun raw => pack (pointer raw)
  have good : body.length < ceiling := by
    rw [show body.length = 8+tape (widths xs) by
      simp only [body,List.length_append,NoritoChecksum.length,tapeLength]]
    exact cap
  have cut := separated good []
  rw [List.append_nil] at cut
  rw [restore,frame,List.drop_left' h,separated (xs := hash) (by rw [d]; decide)]
  change (hash,loop (read ((split (pack body)).1.take 8)) ((split (pack body)).1.drop 8)) = _
  rw [cut]
  simp only [body,List.take_left' (NoritoChecksum.length ..),
    List.drop_left' (NoritoChecksum.length ..),NoritoChecksum.roundtrip small,occurrences (by omega : tape (widths xs) < ceiling)]

theorem unique {h d : Bytes} {ys : List Bytes} (h1 : header.length = 40) (d1 : hash.length = 32)
    (h2 : h.length = 40) (d2 : d.length = 32)
    (a : size (widths xs) ≤ limit) (b : size (widths ys) ≤ limit)
    (eq : frame header hash xs = frame h d ys) : hash = d ∧ xs = ys := by
  have readback := congrArg restore eq
  rw [restored h1 d1 a,restored h2 d2 b] at readback
  exact Prod.mk.inj readback

end SoraSwap.CodeC10ReturnRecord
